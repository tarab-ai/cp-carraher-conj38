import Conj38.Check0

/-! Kernel evaluation of the finite check for start states 25..49 of `startStates`
(99 entries in all), five per theorem to keep the kernel's memory small. -/

namespace Conj38

set_option maxRecDepth 100000 in
theorem check_25 : ((startStates.drop 25).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_30 : ((startStates.drop 30).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_35 : ((startStates.drop 35).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_40 : ((startStates.drop 40).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_45 : ((startStates.drop 45).take 5).all checkStart = true := by
  decide +kernel

end Conj38
