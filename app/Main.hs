module Main (main) where

import Lib

import Data.List (intercalate, sortBy, singleton)
import Data.Function ((&), on)
import Text.Printf (printf)
import qualified Data.Vector as V
import Data.Vector (Vector, fromList, toList, constructN, (!), generate)
import qualified Data.IntMap.Strict as M
import Data.Maybe (fromMaybe)

type Dice = [Int]

safeHead :: [a] -> Maybe a
safeHead []    = Nothing
safeHead (x:_) = Just x

-- N面のダイスとして可能な組み合わせは、1~Nの数字のN個組で合計がN(N+1)/2になるものである。
possibleDiceN :: Int -> [Dice]
possibleDiceN n =
  let

    possibleDiceN' :: Int -> Int -> Int -> [Dice]
    possibleDiceN' sumRemain 1 highest =
      if highest <= sumRemain && sumRemain <= n
        then pure [sumRemain]
        else []

    possibleDiceN' sumRemain sizeRemain highest =
      [highest .. (min n sumRemain)] >>= (\i ->
          (i:) <$> possibleDiceN' (sumRemain - i) (sizeRemain - 1) (max i highest)
        )
  in possibleDiceN' (n * (n + 1) `div` 2) n 1

pairPlus :: Num a => (a, a) -> (a, a) -> (a, a)
pairPlus (a, b) (c, d) = (a+c, b+d)

winRate :: Dice -> Dice -> Double
winRate dice1 dice2 =
  let
    matches = ((\x y -> if x > y then (1, 0) else if x < y then (0, 1) else (0, 0)) <$> dice1 <*> dice2) :: [(Int, Int)]
    (winA, winB) = foldr pairPlus (0, 0) matches
  in
    if winA + winB == 0 then 0.5 else fromIntegral winA / fromIntegral (winA + winB)

showDice :: Dice -> String
showDice dice = "[" <> intercalate "-" (show <$> dice) <> "]"

numberTosquare :: Int -> Char
numberTosquare n = case n of
  0 -> ' '
  1 -> '▁'
  2 -> '▂'
  3 -> '▃'
  4 -> '▄'
  5 -> '▅'
  6 -> '▆'
  7 -> '▇'
  8 -> '█'
  _ -> '█'

showDiceSquare :: Dice -> String
showDiceSquare dice = intercalate "" (singleton . numberTosquare <$> dice)

type WinRateTable = [[Double]]
winRateTable :: [Dice] -> [[Double]]
winRateTable dices = (\diceWinner -> winRate diceWinner <$> dices) <$> dices

prettyPrintTable :: Int -> String
prettyPrintTable n =
  let dices0 = possibleDiceN n
      table0 = winRateTable dices0
      totalrates = sum <$> table0

      dices = snd <$> sortBy (flip compare) (zip totalrates dices0)
      table = winRateTable dices
  in
    intercalate "\n" (
        (\(row, dice) -> intercalate ", " (
            (\rate -> show (round $ rate * 1000.0)) <$> row
          ) <> ", -> " <> showDiceSquare dice <> " " <> showDice dice <> ", " <> show (round (sum row * 1000.0 / fromIntegral (length row)))
        ) <$> zip table dices
      )

winrateOnEnv :: WinRateTable -> Env -> [Double]
winrateOnEnv table env = sum . zipWith (*) env <$> table

normalize :: [Double] -> [Double]
normalize xs = (\x -> x / sum xs) <$> xs

type Env = [Double]
-- 勝率に合わせて次期の環境の使用率が変動
mutateEnv :: WinRateTable -> Env -> Env
mutateEnv table env =
  let
    follower = normalize $ (\x -> max 0 (x - 0.450) ** 5) <$> winrateOnEnv table env

    int = 0.00

    newenv1 = normalize $ zipWith (\f e -> f * (0.2-int) + e * 0.7 + (1/ fromIntegral (length env)) * 0.1) follower env

    inteligent = normalize $ (\x -> max 0 (x - 0.500) ** 5) <$> winrateOnEnv table newenv1
    newenv2 = zipWith3 (\i f e -> i * int + f * (0.2-int) + e * 0.7 + (1/ fromIntegral (length env)) * 0.1) inteligent follower env
  in newenv2



-- あるダイスに対して最大の勝率(面同士で総当たりしたときの勝利数最大)をたたき出すダイスを計算
metaDice :: Dice -> Maybe Dice
metaDice enemy =
  let
    dicesize :: Int
    dicesize = length enemy

    -- 予算：n(n+1)/2
    yosan = (dicesize * (dicesize + 1)) `div` 2


    -- 各面を書き込んだ時点での消費予算と負数でDP
    -- 初期状態：[[Just (消費予算0, 勝数0, ダイス[]), Nothing, ...]]
    dpone :: M.IntMap (M.IntMap (Int, Int, Dice)) -> M.IntMap (M.IntMap (Int, Int, Dice))
    dpone =
      M.foldlWithKey' (\acc used node ->
        M.foldlWithKey' (\acc' loses node@(_, wins, dice) ->
          let largest = case dice of
                []  -> 1
                x:_ -> x
          in foldl (\acc'' face -> 
              let newused = used + face
                  newwins  = wins + length (filter (face >) enemy) - length (filter (face <) enemy)
                  newloses = length (filter (face <) enemy) - length (filter (face >) enemy)
                  newdice = face:dice
              in  M.alter (\oldrow ->
                let row = fromMaybe M.empty oldrow
                in Just $ M.alter (\oldcell ->
                      case oldcell of
                        Just (oldused, oldwins, olddice) ->
                          if newwins > oldwins
                            then Just (newused, newwins, newdice)
                            else oldcell
                        Nothing -> Just (newused, newwins, newdice)
                    ) newloses row
              ) newused acc''
                    
            ) acc' [largest .. (min dicesize (yosan - used))]  
        ) acc node
      ) M.empty

    initial :: M.IntMap (M.IntMap (Int, Int, Dice))
    initial = M.singleton 0 (M.singleton 0 (0, 0, []))

    getBestDice :: M.IntMap (M.IntMap (Int, Int, Dice)) -> Int -> Maybe Dice
    getBestDice dp yosan = do
        row <- M.lookup yosan dp
        (_, _, dice) <- safeHead (M.elems row)
        pure $ reverse dice

  in getBestDice (iterate dpone initial !! dicesize) yosan

metaN :: Dice -> Int -> [(Dice, Int)]
metaN start n =
  let go 0 dice acc = acc
      go k dice acc =
        case metaDice dice of
          Just meta ->
            go (k - 1) meta ((meta, round $ winRate meta dice * 1000):acc)
          Nothing -> acc
  in reverse $ go n start []

main :: IO ()
main = do
  let n = 8
  -- putStrLn $ prettyPrintTable n
  let dices0 = possibleDiceN n
  let table0 = winRateTable dices0
  let totalrates = sum <$> table0

  let dices = snd <$> sortBy (flip compare) (zip totalrates dices0)
  let table = winRateTable dices

  let initialenv = replicate (length dices) (1.0 / fromIntegral (length dices))
  let diceNames = (\(dice, char) -> "(" <> [char] <> ")" <> showDiceSquare dice <> " " <> showDice dice) <$> zip dices ['A' .. 'Z']

  let go :: Int -> Env -> IO ()
      go i env = do
        putStrLn $ "season" <> show i

        zip env (zip (winrateOnEnv table env) diceNames)
          & sortBy (compare `on` (\(envrate, (winrate, name)) -> -winrate))
          & take 15
          & mapM_ (\(envrate, (winrate, name)) -> putStrLn $ name <> ": " <> show (round $ winrate * 1000.0) <> ", " <> printf "%4.1f%%" ( envrate * 100.0))

        _ <- getLine

        go (i + 1) (mutateEnv table env)

  go 0 initialenv
  return ()

{-
if (sizeRemain == 1)
                                    then (
                                        if (i == sumRemain)
                                          then pure [i]
                                          else []
                                      )
                                    else (
                                        if i > sumRemain
                                          then []
                                          else
                                            possibleDiceN' (sumRemain - i) (sizeRemain - 1) (max i highest) >>= \xs -> pure (i:xs)
                                      )
-}

{-
possibleMatches n =
  let go a b s =
        if a == n || b == n
          then [(a,b, reverse s)]
          else go (a+1) b ('o':s) <> go a (b+1) ('x':s)
  in go 0 0 ""

getMatchWinRate matches x =
  sum $ map (\(a, b, _) -> if a > b then (x ** a) * ((1-x) ** b) else 0.0) matches
-}