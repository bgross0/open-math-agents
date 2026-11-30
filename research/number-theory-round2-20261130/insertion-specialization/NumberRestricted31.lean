import NumberPrefixProfile
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
open SharpCheck
def state (baseWeight : Nat × Nat) (num den : Nat) (tops : List Nat) (spent : Nat) : TernaryCheck.State :=
  (baseWeight.1 * num, baseWeight.2 * den, tops, tops.headD 3, spent)
def w1164 : Nat × Nat := (6175089229824, 5786851532573)
def w1165 : Nat × Nat := (1984, 1891)
example : SevenRows.runOf 11 7 66 tab_11_7_66 [(state (1, 1) 221184 208661 [127, 53, 31] 3),(state w1164 1 1 [383, 283, 191, 127, 31] 4),(state w1165 1 1 [61] 0)] 32 31 [31] 52 0 ≠ 0 := by decide +kernel
