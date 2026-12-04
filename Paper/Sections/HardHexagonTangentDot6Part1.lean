import Paper.Sections.HardHexagonTangentData6

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row0 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 0) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 0) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row1 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 1) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 1) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row2 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 2) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 2) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row3 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 3) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 3) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row4 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 4) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 4) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row5 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 5) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 5) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row6 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 6) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 6) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row7 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 7) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 7) (hhRefCol6Base k.val) = 0 := by decide


end Paper.Transfer
