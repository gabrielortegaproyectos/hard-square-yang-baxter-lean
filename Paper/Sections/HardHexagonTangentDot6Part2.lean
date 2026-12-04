import Paper.Sections.HardHexagonTangentData6

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row8 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 8) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 8) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row9 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 9) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 9) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row10 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 10) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 10) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row11 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 11) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 11) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row12 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 12) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 12) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row13 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 13) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 13) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row14 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 14) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 14) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row15 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 15) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 15) (hhRefCol6Base k.val) = 0 := by decide


end Paper.Transfer
