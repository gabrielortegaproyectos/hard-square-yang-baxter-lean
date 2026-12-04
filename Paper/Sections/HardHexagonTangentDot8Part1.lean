import Paper.Sections.HardHexagonTangentData8

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row0 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 0) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 0) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row1 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 1) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 1) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row2 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 2) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 2) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row3 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 3) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 3) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row4 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 4) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 4) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row5 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 5) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 5) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row6 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 6) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 6) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row7 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 7) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 7) (hhRefCol8Base k.val) = 0 := by decide


end Paper.Transfer
