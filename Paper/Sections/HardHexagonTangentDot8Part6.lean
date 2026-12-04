import Paper.Sections.HardHexagonTangentData8

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row40 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 40) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 40) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row41 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 41) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 41) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row42 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 42) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 42) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row43 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 43) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 43) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row44 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 44) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 44) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row45 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 45) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 45) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row46 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 46) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 46) (hhRefCol8Base k.val) = 0 := by decide


end Paper.Transfer
