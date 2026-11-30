import NumberPrefixProfile
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
open SharpCheck
example : SevenRows.runOf 11 7 66 tab_11_7_66 [(196608,185039,[127,47,31],127,1),(294912,278287,[191,47,31],191,2)]
    1536 1457 [47,31] 106 1 ≠ 0 := by decide +kernel
