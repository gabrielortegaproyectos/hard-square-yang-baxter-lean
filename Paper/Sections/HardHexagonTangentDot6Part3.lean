import Paper.Sections.HardHexagonTangentData6

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row16 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 16) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 16) (hhRefCol6Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel6_row17 : ∀ k : Fin 18,
    hhDot (hhRefRow6Base 17) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base 17) (hhRefCol6Base k.val) = 0 := by decide


end Paper.Transfer
