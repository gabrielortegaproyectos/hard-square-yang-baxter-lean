import Paper.Sections.BinaryCommutation4AllSupports
import Paper.Sections.TransferCommutingShifts

namespace Paper.Transfer

open Paper.FaceEquation

/-- Full equivalence at circumference four in the canonical gauge.
Unlike `binaryCommutation 3`, this also allows the zero transfer matrix. -/
theorem binary4_commute_iff (z : ℂ) (W : BinaryWeights ℂ) (hz : z ≠ 0) :
    commute (n:=3) (pureFace z 1 1 1) W ↔
      ∃ k : ℂ, transfer (n:=3) W = k • transfer (pureFace z 1 1 1) ∨
        transfer (n:=3) W = k • transfer (shiftFace (K:=ℂ)) ∨
        transfer (n:=3) W = k • transfer (inverseShiftFace (K:=ℂ)) :=
  ⟨binary4_commute_classification z W hz, binary_commute_of_classification z W⟩

theorem binaryCommutation_four : binaryCommutation 3 := by
  intro z hz W _
  exact binary4_commute_iff z W hz

end Paper.Transfer
