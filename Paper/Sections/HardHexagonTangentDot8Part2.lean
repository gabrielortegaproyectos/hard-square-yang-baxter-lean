import Paper.Sections.HardHexagonTangentData8

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row8 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 8) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 8) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row9 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 9) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 9) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row10 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 10) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 10) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row11 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 11) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 11) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row12 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 12) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 12) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row13 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 13) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 13) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row14 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 14) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 14) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row15 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 15) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 15) (hhRefCol8Base k.val) = 0 := by decide


end Paper.Transfer
