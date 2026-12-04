import Paper.Sections.TransferMatrices

namespace Paper.Transfer

open Paper.FaceEquation

/-- The right shift commutes with every homogeneous binary transfer matrix,
for arbitrary circumference and without any nonzero-weight hypothesis. -/
theorem transfer_commute_shift {n : ℕ} (W : BinaryWeights ℂ) :
    commute (n:=n) W (shiftFace (K:=ℂ)) := by
  classical
  unfold commute
  ext x y
  simp only [Matrix.mul_apply, transfer_shift_entry, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  have hleft : (∑ j : Row n, if j=shiftRow y then transfer W x j else 0) =
      transfer W x (shiftRow y) := by
    rw [Finset.sum_eq_single (shiftRow y)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hright : (∑ j : Row n, if x=shiftRow j then transfer W j y else 0) =
      transfer W (unshiftRow x) y := by
    have he : shiftRow (unshiftRow x)=x := (rowShift n).right_inv x
    rw [Finset.sum_eq_single (unshiftRow x)]
    · simp [he]
    · intro j _ hj
      have hn : x≠shiftRow j := by
        intro h
        apply hj
        apply (rowShift n).injective
        exact h.symm.trans he.symm
      simp [hn]
    · simp
  rw [hleft,hright]
  have he : shiftRow (unshiftRow x)=x := (rowShift n).right_inv x
  simpa only [he] using transfer_shift_covariant W (unshiftRow x) y

/-- The inverse shift also commutes with every homogeneous transfer. -/
theorem transfer_commute_inverse_shift {n : ℕ} (W : BinaryWeights ℂ) :
    commute (n:=n) W (inverseShiftFace (K:=ℂ)) := by
  classical
  unfold commute
  ext x y
  simp only [Matrix.mul_apply, transfer_inverse_shift_entry, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  have hleft : (∑ j : Row n, if y=shiftRow j then transfer W x j else 0) =
      transfer W x (unshiftRow y) := by
    have he : shiftRow (unshiftRow y)=y := (rowShift n).right_inv y
    rw [Finset.sum_eq_single (unshiftRow y)]
    · simp [he]
    · intro j _ hj
      have hn : y≠shiftRow j := by
        intro h
        apply hj
        apply (rowShift n).injective
        exact h.symm.trans he.symm
      simp [hn]
    · simp
  have hright : (∑ j : Row n, if j=shiftRow x then transfer W j y else 0) =
      transfer W (shiftRow x) y := by
    rw [Finset.sum_eq_single (shiftRow x)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hleft,hright]
  have he : shiftRow (unshiftRow y)=y := (rowShift n).right_inv y
  symm
  simpa only [he] using transfer_shift_covariant W x (unshiftRow y)

/-- Converse of the canonical matrix classification, at every circumference.
It is not necessary to repeat the finite calculation for this direction. -/
theorem binary_commute_of_classification {n : ℕ} (z : ℂ) (W : BinaryWeights ℂ)
    (h : ∃ k : ℂ, transfer (n:=n) W=k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=n) W=k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=n) W=k • transfer (inverseShiftFace (K:=ℂ))) :
    commute (n:=n) (pureFace z 1 1 1) W := by
  classical
  rcases h with ⟨k,h|h|h⟩
  · unfold commute
    rw [h,Matrix.mul_smul,Matrix.smul_mul]
  · have hs := transfer_commute_shift (n:=n) (pureFace z 1 1 1)
    unfold commute at hs ⊢
    rw [h,Matrix.mul_smul,Matrix.smul_mul,hs]
  · have hs := transfer_commute_inverse_shift (n:=n) (pureFace z 1 1 1)
    unfold commute at hs ⊢
    rw [h,Matrix.mul_smul,Matrix.smul_mul,hs]

end Paper.Transfer
