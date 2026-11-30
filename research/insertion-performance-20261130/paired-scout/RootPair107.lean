import NumberPrefixProfile
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
open SharpCheck
example : SevenRows.runOf 11 7 66 tab_11_7_66 []
    165888 155899 [107,47,31] 107 4 ≠ 0 := by decide +kernel
