import Paper.Sections.HardHexagonTangentData8

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row32 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 32) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 32) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row33 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 33) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 33) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row34 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 34) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 34) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row35 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 35) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 35) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row36 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 36) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 36) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row37 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 37) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 37) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row38 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 38) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 38) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row39 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 39) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 39) (hhRefCol8Base k.val) = 0 := by decide


end Paper.Transfer
