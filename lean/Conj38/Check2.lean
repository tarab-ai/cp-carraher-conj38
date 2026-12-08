import Conj38.Check1

/-! Kernel evaluation of the finite check for start states 50..74 of `startStates`
(99 entries in all), five per theorem to keep the kernel's memory small. -/

namespace Conj38

set_option maxRecDepth 100000 in
theorem check_50 : ((startStates.drop 50).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_55 : ((startStates.drop 55).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_60 : ((startStates.drop 60).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_65 : ((startStates.drop 65).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_70 : ((startStates.drop 70).take 5).all checkStart = true := by
  decide +kernel

end Conj38
