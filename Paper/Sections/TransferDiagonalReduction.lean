import Paper.Sections.TransferMatrices
import Paper.Sections.TransferCommutingShifts
import Paper.Sections.BinaryCommutation4AllSupports

namespace Paper.Transfer

open Paper.FaceEquation

/-- Conjugation by a nonvanishing diagonal, written entrywise. -/
noncomputable def rowConjugate {n : ℕ} (d : Row n → ℂ)
    (M : Matrix (Row n) (Row n) ℂ) : Matrix (Row n) (Row n) ℂ :=
  fun x y => (d x)⁻¹ * M x y * d y

theorem rowConjugate_mul {n : ℕ} (d : Row n → ℂ)
    (hd : ∀ x, d x ≠ 0) (M N : Matrix (Row n) (Row n) ℂ) :
    rowConjugate d (M * N) = rowConjugate d M * rowConjugate d N := by
  classical
  ext x y
  simp only [rowConjugate, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd x, hd j]

theorem rowConjugate_injective {n : ℕ} (d : Row n → ℂ)
    (hd : ∀ x, d x ≠ 0) : Function.Injective (rowConjugate d) := by
  intro M N h
  ext x y
  have he := congrFun (congrFun h x) y
  change (d x)⁻¹ * M x y * d y = (d x)⁻¹ * N x y * d y at he
  exact (mul_left_cancel₀ (inv_ne_zero (hd x))) (mul_right_cancel₀ (hd y) he)

theorem rowConjugate_commute_iff {n : ℕ} (d : Row n → ℂ)
    (hd : ∀ x, d x ≠ 0) (M N : Matrix (Row n) (Row n) ℂ) :
    M * N = N * M ↔ rowConjugate d M * rowConjugate d N =
      rowConjugate d N * rowConjugate d M := by
  rw [← rowConjugate_mul d hd M N, ← rowConjugate_mul d hd N M]
  exact ⟨congrArg (rowConjugate d), fun he => rowConjugate_injective d hd he⟩

/-- Any pure face with nonzero bottom factors is conjugate to the canonical
face of the same activity, without a choice of roots. -/
theorem pure_transfer_conjugate {n : ℕ} (A B C D : ℂ) (h : C * D ≠ 0) :
    rowConjugate (fun x : Row n => (C * D) ^ count x)
      (transfer (pureFace A B C D)) =
      transfer (pureFace ((A * B) * (C * D)) 1 1 1) := by
  classical
  ext x y
  change ((C*D)^count x)⁻¹ * transfer (pureFace A B C D) x y *
      (C*D)^count y = transfer (pureFace ((A*B)*(C*D)) 1 1 1) x y
  rw [pure_transfer_entry, pure_transfer_entry]
  by_cases hc : compatible x y
  · rw [if_pos hc, if_pos hc]
    simp only [mul_one, one_pow, one_mul]
    rw [← mul_assoc ((C*D)^count x)⁻¹ ((C*D)^count x) ((A*B)^count y),
      inv_mul_cancel₀ (pow_ne_zero (count x) h), one_mul, mul_pow]
    simp only [mul_pow]
  · simp [hc]

/-- Facewise products induce entrywise products of row transfer matrices. -/
theorem transfer_facewise_mul {n : ℕ} (W V : BinaryWeights ℂ) (x y : Row n) :
    transfer (fun i => W i * V i) x y = transfer W x y * transfer V x y := by
  have hl (a b c d : Bit) : binary (fun i => W i * V i) a b c d =
      binary W a b c d * binary V a b c d := by
    cases hi : faceIndex a b c d <;> simp [binary, hi]
  simp only [transfer, hl, Finset.prod_mul_distrib]

theorem transfer_incompatible_zero {n : ℕ} (W : BinaryWeights ℂ)
    (x y : Row n) (h : ¬ compatible x y) : transfer W x y = 0 := by
  classical
  change ¬ (∀ i, ¬(x.val i=1 ∧ y.val i=1)) at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold transfer
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi.1, hi.2]
  generalize y.val (i+1) = b
  generalize x.val (i+1) = d
  fin_cases b <;> fin_cases d <;> simp [binary,faceIndex]

/-- The conjugated matrix still comes from a homogeneous binary face. -/
noncomputable def diagonalTwist (r : ℂ) (W : BinaryWeights ℂ) : BinaryWeights ℂ :=
  fun i => W i * pureFace r 1 r⁻¹ 1 i

theorem transfer_diagonalTwist {n : ℕ} (r : ℂ) (W : BinaryWeights ℂ) :
    transfer (n:=n) (diagonalTwist r W) =
      rowConjugate (fun x : Row n => r ^ count x) (transfer W) := by
  classical
  ext x y
  change transfer (fun i => W i * pureFace r 1 r⁻¹ 1 i) x y =
    (r^count x)⁻¹ * transfer W x y * r^count y
  rw [transfer_facewise_mul, pure_transfer_entry]
  by_cases h : compatible x y
  · rw [if_pos h]
    simp only [mul_one, inv_pow]
    ring
  · rw [if_neg h, transfer_incompatible_zero W x y h]
    simp

/-- Exact reduction of the general commutation equations to canonical Q. -/
theorem pure_commute_reduce {n : ℕ} (A B C D : ℂ) (h : C*D ≠ 0)
    (W : BinaryWeights ℂ) :
    commute (n:=n) (pureFace A B C D) W ↔
      commute (n:=n) (pureFace ((A*B)*(C*D)) 1 1 1) (diagonalTwist (C*D) W) := by
  classical
  unfold commute
  rw [transfer_diagonalTwist, ← pure_transfer_conjugate (n:=n) A B C D h]
  exact rowConjugate_commute_iff _ (fun x => pow_ne_zero (count x) h) _ _

end Paper.Transfer
