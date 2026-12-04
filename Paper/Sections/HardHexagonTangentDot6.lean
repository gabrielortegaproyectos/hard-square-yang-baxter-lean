import Paper.Sections.HardHexagonTangentDot6Part1
import Paper.Sections.HardHexagonTangentDot6Part2
import Paper.Sections.HardHexagonTangentDot6Part3

namespace Paper.Transfer

open Paper.FaceEquation

theorem hhBaseKernel6 (i k : Fin 18) :
    hhDot (hhRefRow6Base i.val) (hhSlopeCol6Base k.val) -
      hhDot (hhSlopeRow6Base i.val) (hhRefCol6Base k.val) = 0 := by
  fin_cases i
  · exact hhBaseKernel6_row0 k
  · exact hhBaseKernel6_row1 k
  · exact hhBaseKernel6_row2 k
  · exact hhBaseKernel6_row3 k
  · exact hhBaseKernel6_row4 k
  · exact hhBaseKernel6_row5 k
  · exact hhBaseKernel6_row6 k
  · exact hhBaseKernel6_row7 k
  · exact hhBaseKernel6_row8 k
  · exact hhBaseKernel6_row9 k
  · exact hhBaseKernel6_row10 k
  · exact hhBaseKernel6_row11 k
  · exact hhBaseKernel6_row12 k
  · exact hhBaseKernel6_row13 k
  · exact hhBaseKernel6_row14 k
  · exact hhBaseKernel6_row15 k
  · exact hhBaseKernel6_row16 k
  · exact hhBaseKernel6_row17 k

theorem hhTableKernel6 (i k : Fin 36) :
    hhDot (hhRefRow6 i) (hhSlopeCol6 k) -
      hhDot (hhSlopeRow6 i) (hhRefCol6 k) = 0 := by
  exact hhEmbedKernel (by decide : 0 < 18)
    (fun j => hhRefRow6Base j.val) (fun j => hhSlopeRow6Base j.val)
    (fun j => hhRefCol6Base j.val) (fun j => hhSlopeCol6Base j.val)
    (fun j => (hhBaseLength6 j).1) (fun j => (hhBaseLength6 j).2.1)
    (fun j => (hhBaseLength6 j).2.2.1) (fun j => (hhBaseLength6 j).2.2.2)
    hhBaseKernel6 i k

end Paper.Transfer
