import Conj38.Check2

/-! Kernel evaluation of the finite check for start states 75..98 of `startStates`
(99 entries in all), five per theorem to keep the kernel's memory small. -/

namespace Conj38

set_option maxRecDepth 100000 in
theorem check_75 : ((startStates.drop 75).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_80 : ((startStates.drop 80).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_85 : ((startStates.drop 85).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_90 : ((startStates.drop 90).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_95 : ((startStates.drop 95).take 4).all checkStart = true := by
  decide +kernel

end Conj38
