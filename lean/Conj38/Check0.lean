import Conj38.Compute

/-! Kernel evaluation of the finite check for start states 0..24 of `startStates`
(99 entries in all), five per theorem to keep the kernel's memory small. -/

namespace Conj38

set_option maxRecDepth 100000 in
theorem check_0 : ((startStates.drop 0).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_5 : ((startStates.drop 5).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_10 : ((startStates.drop 10).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_15 : ((startStates.drop 15).take 5).all checkStart = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_20 : ((startStates.drop 20).take 5).all checkStart = true := by
  decide +kernel

end Conj38
