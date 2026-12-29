import H4LinesMargins

/-! # 余次元 2,5,8 の全分割で使う完全対称式の係数
各欄は Lean のカーネルで count との一致を証明する。
-/
namespace H4.Stacks433.EulerGeometry.Lines.Vieta
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def axis2 : List (List ℕ) :=
  [[2],[1,1]]

def axis5 : List (List ℕ) :=
  [[1,1,1,1,1],[1,1,1,2],[1,1,3],[1,2,2],[1,4],[2,3],[5]]

def axis8 : List (List ℕ) :=
  [[1,1,1,1,1,3],[1,1,1,1,4],[1,1,1,5],[1,1,2,4],[1,1,3,3],[1,2,2,3],[1,2,5],[1,3,4],[1,7],[2,2,2,2],[2,2,4],[2,3,3],[4,4],[8]]

def values (a : List (List ℕ)) (w : List ℕ) : List ℕ := a.map fun b => count 6 b w

theorem values_0 : values axis2 [1] =
    [1,1] := by decide +kernel

theorem values_1 : values axis2 [0,0] =
    [1,2] := by decide +kernel

theorem values_2 : values axis5 [4] =
    [1,1,1,1,1,1,1] := by decide +kernel

theorem values_3 : values axis5 [0,3] =
    [5,4,3,3,2,2,1] := by decide +kernel

theorem values_4 : values axis5 [1,2] =
    [10,7,4,5,2,3,1] := by decide +kernel

theorem values_5 : values axis5 [0,0,2] =
    [20,13,7,8,3,4,1] := by decide +kernel

theorem values_6 : values axis5 [0,0,0,1] =
    [60,33,13,18,4,7,1] := by decide +kernel

theorem values_7 : values axis5 [0,0,0,0,0] =
    [120,60,20,30,5,10,1] := by decide +kernel

theorem values_8 : values axis8 [7] =
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel

theorem values_9 : values axis8 [0,6] =
    [6,5,4,4,4,4,3,3,2,4,3,3,2,1] := by decide +kernel

theorem values_10 : values axis8 [1,5] =
    [16,11,7,8,8,9,5,5,2,10,6,6,3,1] := by decide +kernel

theorem values_11 : values axis8 [2,4] =
    [26,15,8,11,12,14,6,7,2,16,8,9,4,1] := by decide +kernel

theorem values_12 : values axis8 [0,0,5] =
    [31,21,13,14,14,15,8,8,3,16,9,9,4,1] := by decide +kernel

theorem values_13 : values axis8 [0,1,4] =
    [71,39,19,25,26,31,12,13,3,36,16,17,6,1] := by decide +kernel

theorem values_14 : values axis8 [0,2,3] =
    [100,47,20,31,36,43,13,17,3,52,20,23,8,1] := by decide +kernel

theorem values_15 : values axis8 [0,0,0,4] =
    [136,73,34,43,44,52,19,20,4,60,25,26,8,1] := by decide +kernel

theorem values_16 : values axis8 [0,0,1,3] =
    [265,115,43,68,76,96,25,31,4,120,40,45,12,1] := by decide +kernel

theorem values_17 : values axis8 [0,0,0,0,3] =
    [500,209,73,115,126,162,39,47,5,204,63,70,16,1] := by decide +kernel

theorem values_18 : values axis8 [0,0,0,1,2] =
    [820,286,85,160,194,260,47,66,5,348,89,108,22,1] := by decide +kernel

theorem values_19 : values axis8 [0,0,0,0,0,2] =
    [1520,500,136,265,320,440,71,100,6,600,140,170,30,1] := by decide +kernel

theorem values_20 : values axis5 [0,1,1] =
    [30,18,8,11,3,5,1] := by decide +kernel

theorem values_21 : values axis8 [0,0,0,0,0,0,0,0] =
    [6720,1680,336,840,1120,1680,168,280,8,2520,420,560,70,1] := by decide +kernel

theorem values_22 : values axis8 [0,0,0,0,0,0,1] =
    [3720,1020,228,525,680,990,117,185,7,1440,270,350,50,1] := by decide +kernel

theorem values_23 : values axis8 [0,0,0,0,1,1] =
    [2040,606,150,324,412,584,80,122,6,828,173,220,36,1] := by decide +kernel

theorem values_24 : values axis8 [0,0,1,1,1] =
    [1110,354,96,198,248,345,54,80,5,480,111,139,26,1] := by decide +kernel

theorem values_25 : values axis8 [0,0,2,2] =
    [320,126,44,76,92,116,26,36,4,148,45,54,14,1] := by decide +kernel

theorem values_26 : values axis8 [0,1,1,2] =
    [440,162,52,96,116,154,31,43,4,204,57,69,16,1] := by decide +kernel

theorem values_27 : values axis8 [1,1,1,1] =
    [600,204,60,120,148,204,36,52,4,282,72,88,19,1] := by decide +kernel

theorem values_28 : values axis8 [1,1,3] =
    [140,63,25,40,45,57,16,20,3,72,26,29,9,1] := by decide +kernel

theorem values_29 : values axis8 [1,2,2] =
    [170,70,26,45,54,69,17,23,3,88,29,35,10,1] := by decide +kernel

theorem values_30 : values axis8 [3,3] =
    [30,16,8,12,14,16,6,8,2,19,9,10,5,1] := by decide +kernel

#print axioms values_21
#print axioms values_22
end H4.Stacks433.EulerGeometry.Lines.Vieta
