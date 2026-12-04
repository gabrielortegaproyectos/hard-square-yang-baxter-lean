import Paper.Sections.NearFullClassification

namespace Paper.NearFullSupport

open Paper.FaceEquation

/-- Uniqueness of the branch (D.1) under its two prescribed zero entries
    and the four nonzero free parameters. Derived from the full FYB. -/
theorem branchR_unique {K : Type*} [Field K] {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1)
    (hr2 : r 2 = 0) (hr3 : r 3 = 0)
    (hp0 : p 0 ≠ 0) (hr0 : r 0 ≠ 0)
    (hr1 : r 1 ≠ 0) (hr5 : r 5 ≠ 0) :
    p = branchRP A B C D (p 0) (r 0) (r 1) (r 5) ∧
    r = branchRR (r 0) (r 1) (r 5) := by
  have e0 := h 0 1 0 0 0 0
  have e1 := h 0 0 1 0 0 0
  have e2 := h 0 0 1 0 1 0
  have e3 := h 0 0 0 1 0 0
  have e4 := h 0 1 0 1 0 0
  have e5 := h 0 0 0 1 0 1
  have e7 := h 0 0 0 0 1 0
  have e8 := h 0 0 0 0 0 1
  simp [Fin.sum_univ_two, binary, faceIndex, pureFace, hr2, hr3]
    at e0 e1 e2 e3 e4 e5 e7 e8
  have hp5 : p 5 = A * p 0 * r 0 / r 5 := by
    apply (eq_div_iff hr5).2
    linear_combination -e7
  have hp3 : p 3 = B * p 0 * r 5 / r 0 := by
    apply (eq_div_iff hr0).2
    linear_combination -e3
  have hp1 : p 1 = D * p 0 * r 0 / r 1 := by
    apply (eq_div_iff hr1).2
    linear_combination e0
  have hp1nz : p 1 ≠ 0 := by
    rw [hp1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hD hp0) hr0) hr1
  have hp3nz : p 3 ≠ 0 := by
    rw [hp3]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hB hp0) hr5) hr0
  have hr6rough : r 6 = D * p 3 * r 0 / (B * p 1) := by
    apply (eq_div_iff (mul_ne_zero hB hp1nz)).2
    linear_combination e4
  have hr4rough : r 4 = B * p 1 * r 0 / (D * p 3) := by
    apply (eq_div_iff (mul_ne_zero hD hp3nz)).2
    linear_combination e1
  have hr6 : r 6 = r 1 * r 5 / r 0 := by
    rw [hr6rough, hp1, hp3]
    field_simp [hA, hB, hC, hD, hp0, hr0, hr1, hr5]
  have hr4 : r 4 = r 0 ^ 3 / (r 1 * r 5) := by
    rw [hr4rough, hp1, hp3]
    field_simp [hA, hB, hC, hD, hp0, hr0, hr1, hr5]
  have hr4nz : r 4 ≠ 0 := by
    rw [hr4]
    exact div_ne_zero (pow_ne_zero 3 hr0) (mul_ne_zero hr1 hr5)
  have hp2rough : p 2 = C * p 5 * r 0 / (A * r 4) := by
    apply (eq_div_iff (mul_ne_zero hA hr4nz)).2
    linear_combination -e8
  have hp6rough : p 6 = A * D * p 3 * r 4 / (B * r 5) := by
    apply (eq_div_iff (mul_ne_zero hB hr5)).2
    linear_combination -e2
  have hp4rough : p 4 = B * C * p 5 * r 5 / (A * r 4) := by
    apply (eq_div_iff (mul_ne_zero hA hr4nz)).2
    linear_combination -e5
  have hp2 : p 2 = C * p 0 * r 1 / r 0 := by
    rw [hp2rough, hp5, hr4]
    field_simp [hA, hB, hC, hD, hp0, hr0, hr1, hr5]
  have hp6 : p 6 = A * D * p 0 * r 0 ^ 2 / (r 1 * r 5) := by
    rw [hp6rough, hp3, hr4]
    field_simp [hA, hB, hC, hD, hp0, hr0, hr1, hr5]
  have hp4 : p 4 = B * C * p 0 * r 1 * r 5 / r 0 ^ 2 := by
    rw [hp4rough, hp5, hr4]
    field_simp [hA, hB, hC, hD, hp0, hr0, hr1, hr5]
  constructor
  · funext i
    fin_cases i
    · rfl
    · simpa [branchRP] using hp1
    · simpa [branchRP] using hp2
    · simpa [branchRP] using hp3
    · simpa [branchRP] using hp4
    · simpa [branchRP] using hp5
    · simpa [branchRP] using hp6
  · funext i
    fin_cases i
    · rfl
    · rfl
    · simpa [branchRR] using hr2
    · simpa [branchRR] using hr3
    · simpa [branchRR] using hr4
    · rfl
    · simpa [branchRR] using hr6

end Paper.NearFullSupport
