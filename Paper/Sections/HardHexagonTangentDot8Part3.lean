import Paper.Sections.HardHexagonTangentData8

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row16 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 16) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 16) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row17 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 17) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 17) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row18 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 18) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 18) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row19 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 19) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 19) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row20 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 20) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 20) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row21 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 21) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 21) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row22 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 22) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 22) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row23 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 23) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 23) (hhRefCol8Base k.val) = 0 := by decide


end Paper.Transfer
