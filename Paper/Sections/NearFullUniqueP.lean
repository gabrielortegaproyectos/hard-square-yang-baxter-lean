import Paper.Sections.NearFullUniqueR

namespace Paper.NearFullSupport

open Paper.FaceEquation

/-- Uniqueness of branch (D.2), given p2=p3=0 and the four nonzero
    parameters p0,p1,p5,r0. Derived from the full 64-boundary FYB. -/
theorem branchP_unique {K : Type*} [Field K] {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1)
    (hp2 : p 2 = 0) (hp3 : p 3 = 0)
    (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0)
    (hp5 : p 5 ≠ 0) (hr0 : r 0 ≠ 0) :
    p = branchPP (p 0) (p 1) (p 5) ∧
    r = branchPR A B C D (p 0) (p 1) (p 5) (r 0) := by
  have e0 := h 0 1 0 0 0 0
  have e1 := h 0 0 1 0 0 0
  have e2 := h 0 0 1 0 1 0
  have e3 := h 0 0 0 1 0 0
  have e4 := h 0 1 0 1 0 0
  have e5 := h 0 0 0 1 0 1
  have e7 := h 0 0 0 0 1 0
  have e8 := h 0 0 0 0 0 1
  simp [Fin.sum_univ_two, binary, faceIndex, pureFace, hp2, hp3]
    at e0 e1 e2 e3 e4 e5 e7 e8
  have hr1 : r 1 = D * p 0 * r 0 / p 1 := by
    apply (eq_div_iff hp1).2
    linear_combination e0
  have hr5 : r 5 = A * p 0 * r 0 / p 5 := by
    apply (eq_div_iff hp5).2
    linear_combination -e7
  have hr3 : r 3 = B * p 1 * r 0 / p 0 := by
    apply (eq_div_iff hp0).2
    linear_combination e1
  have hr2 : r 2 = C * p 5 * r 0 / p 0 := by
    apply (eq_div_iff hp0).2
    linear_combination -e8
  have hr3nz : r 3 ≠ 0 := by
    rw [hr3]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hB hp1) hr0) hp0
  have hr5nz : r 5 ≠ 0 := by
    rw [hr5]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hA hp0) hr0) hp5
  have hp4rough : p 4 = B * p 0 * r 5 / (A * r 3) := by
    apply (eq_div_iff (mul_ne_zero hA hr3nz)).2
    linear_combination -e3
  have hp6rough : p 6 = A * p 0 * r 3 / (B * r 5) := by
    apply (eq_div_iff (mul_ne_zero hB hr5nz)).2
    linear_combination -e2
  have hp4 : p 4 = p 0 ^ 3 / (p 1 * p 5) := by
    rw [hp4rough, hr5, hr3]
    field_simp [hA, hB, hC, hD, hp0, hp1, hp5, hr0]
  have hp6 : p 6 = p 1 * p 5 / p 0 := by
    rw [hp6rough, hr3, hr5]
    field_simp [hA, hB, hC, hD, hp0, hp1, hp5, hr0]
  have hp4nz : p 4 ≠ 0 := by
    rw [hp4]
    exact div_ne_zero (pow_ne_zero 3 hp0) (mul_ne_zero hp1 hp5)
  have hr4rough : r 4 = B * C * p 5 * r 5 / (A * p 4) := by
    apply (eq_div_iff (mul_ne_zero hA hp4nz)).2
    linear_combination -e5
  have hr6rough : r 6 = A * D * p 4 * r 3 / (B * p 1) := by
    apply (eq_div_iff (mul_ne_zero hB hp1)).2
    linear_combination e4
  have hr4 : r 4 = B * C * p 1 * p 5 * r 0 / p 0 ^ 2 := by
    rw [hr4rough, hp4, hr5]
    field_simp [hA, hB, hC, hD, hp0, hp1, hp5, hr0]
  have hr6 : r 6 = A * D * p 0 ^ 2 * r 0 / (p 1 * p 5) := by
    rw [hr6rough, hp4, hr3]
    field_simp [hA, hB, hC, hD, hp0, hp1, hp5, hr0]
  constructor
  · funext i
    fin_cases i
    · rfl
    · rfl
    · simpa [branchPP] using hp2
    · simpa [branchPP] using hp3
    · simpa [branchPP] using hp4
    · rfl
    · simpa [branchPP] using hp6
  · funext i
    fin_cases i
    · rfl
    · simpa [branchPR] using hr1
    · simpa [branchPR] using hr2
    · simpa [branchPR] using hr3
    · simpa [branchPR] using hr4
    · simpa [branchPR] using hr5
    · simpa [branchPR] using hr6

end Paper.NearFullSupport
