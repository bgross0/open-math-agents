import NumberPrefixProfile
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
open SharpCheck
example : SevenRows.runOf 11 7 66 tab_11_7_66 []
    1152 1081 [47,23] 562 2 ≠ 0 := by decide +kernel
example : SevenRows.runOf 11 7 66 tab_11_7_66 []
    1536 1457 [47,31] 106 1 ≠ 0 := by decide +kernel
