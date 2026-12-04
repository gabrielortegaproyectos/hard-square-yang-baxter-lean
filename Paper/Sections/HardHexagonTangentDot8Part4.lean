import Paper.Sections.HardHexagonTangentData8

namespace Paper.Transfer

open Paper.FaceEquation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row24 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 24) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 24) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row25 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 25) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 25) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row26 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 26) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 26) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row27 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 27) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 27) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row28 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 28) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 28) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row29 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 29) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 29) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row30 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 30) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 30) (hhRefCol8Base k.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hhBaseKernel8_row31 : ∀ k : Fin 47,
    hhDot (hhRefRow8Base 31) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base 31) (hhRefCol8Base k.val) = 0 := by decide


end Paper.Transfer
