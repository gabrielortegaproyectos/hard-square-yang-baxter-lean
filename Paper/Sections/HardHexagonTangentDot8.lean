import Paper.Sections.HardHexagonTangentDot8Part1
import Paper.Sections.HardHexagonTangentDot8Part2
import Paper.Sections.HardHexagonTangentDot8Part3
import Paper.Sections.HardHexagonTangentDot8Part4
import Paper.Sections.HardHexagonTangentDot8Part5
import Paper.Sections.HardHexagonTangentDot8Part6

namespace Paper.Transfer

open Paper.FaceEquation

theorem hhBaseKernel8 (i k : Fin 47) :
    hhDot (hhRefRow8Base i.val) (hhSlopeCol8Base k.val) -
      hhDot (hhSlopeRow8Base i.val) (hhRefCol8Base k.val) = 0 := by
  fin_cases i
  · exact hhBaseKernel8_row0 k
  · exact hhBaseKernel8_row1 k
  · exact hhBaseKernel8_row2 k
  · exact hhBaseKernel8_row3 k
  · exact hhBaseKernel8_row4 k
  · exact hhBaseKernel8_row5 k
  · exact hhBaseKernel8_row6 k
  · exact hhBaseKernel8_row7 k
  · exact hhBaseKernel8_row8 k
  · exact hhBaseKernel8_row9 k
  · exact hhBaseKernel8_row10 k
  · exact hhBaseKernel8_row11 k
  · exact hhBaseKernel8_row12 k
  · exact hhBaseKernel8_row13 k
  · exact hhBaseKernel8_row14 k
  · exact hhBaseKernel8_row15 k
  · exact hhBaseKernel8_row16 k
  · exact hhBaseKernel8_row17 k
  · exact hhBaseKernel8_row18 k
  · exact hhBaseKernel8_row19 k
  · exact hhBaseKernel8_row20 k
  · exact hhBaseKernel8_row21 k
  · exact hhBaseKernel8_row22 k
  · exact hhBaseKernel8_row23 k
  · exact hhBaseKernel8_row24 k
  · exact hhBaseKernel8_row25 k
  · exact hhBaseKernel8_row26 k
  · exact hhBaseKernel8_row27 k
  · exact hhBaseKernel8_row28 k
  · exact hhBaseKernel8_row29 k
  · exact hhBaseKernel8_row30 k
  · exact hhBaseKernel8_row31 k
  · exact hhBaseKernel8_row32 k
  · exact hhBaseKernel8_row33 k
  · exact hhBaseKernel8_row34 k
  · exact hhBaseKernel8_row35 k
  · exact hhBaseKernel8_row36 k
  · exact hhBaseKernel8_row37 k
  · exact hhBaseKernel8_row38 k
  · exact hhBaseKernel8_row39 k
  · exact hhBaseKernel8_row40 k
  · exact hhBaseKernel8_row41 k
  · exact hhBaseKernel8_row42 k
  · exact hhBaseKernel8_row43 k
  · exact hhBaseKernel8_row44 k
  · exact hhBaseKernel8_row45 k
  · exact hhBaseKernel8_row46 k

theorem hhTableKernel8 (i k : Fin 94) :
    hhDot (hhRefRow8 i) (hhSlopeCol8 k) -
      hhDot (hhSlopeRow8 i) (hhRefCol8 k) = 0 := by
  exact hhEmbedKernel (by decide : 0 < 47)
    (fun j => hhRefRow8Base j.val) (fun j => hhSlopeRow8Base j.val)
    (fun j => hhRefCol8Base j.val) (fun j => hhSlopeCol8Base j.val)
    (fun j => (hhBaseLength8 j).1) (fun j => (hhBaseLength8 j).2.1)
    (fun j => (hhBaseLength8 j).2.2.1) (fun j => (hhBaseLength8 j).2.2.2)
    hhBaseKernel8 i k

end Paper.Transfer
