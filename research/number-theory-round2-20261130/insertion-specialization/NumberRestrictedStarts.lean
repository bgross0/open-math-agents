import NumberPrefixProfile
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
open SharpCheck
example : SevenRows.runOf 11 7 66 tab_11_7_66
    [(866304,811831,[751,23],751,2), (1728,1633,[71,23],71,3),
     (3072,2921,[127,23],127,1), (1296,1219,[53,23],53,4)]
    24 23 [23] 23 1 ≠ 0 := by decide +kernel
example : SevenRows.runOf 11 7 66 tab_11_7_66 []
    48 47 [47] 47 1 ≠ 0 := by decide +kernel
