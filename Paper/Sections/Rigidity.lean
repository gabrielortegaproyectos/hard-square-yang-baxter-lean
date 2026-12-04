import Paper.Sections.NearFullUniqueP

namespace Paper.Rigidity

open Paper.FaceEquation Paper.Support Paper.NearFullSupport

/-- Nonzero as a face, not necessarily on every admissible configuration. -/
def NonzeroFace {K : Type*} [Zero K] (w : BinaryWeights K) : Prop :=
  ∃ i : Fin 7, w i ≠ 0

private theorem cancel {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

/-- Rigidity when P alone has full support. -/
theorem rigidity_of_full_P {K : Type*} [Field K] {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (p r : BinaryWeights K)
    (hp : FullSupport p) (hr : NonzeroFace r)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) ρ) :
    ρ = 1 ∧ p = branchRP A B C D (p 0) (r 0) (r 1) (r 5) ∧
      r = branchRR (r 0) (r 1) (r 5) := by
  obtain ⟨f1, f2, _⟩ := scalar_auxiliary_from_fyb hB hC hρ p r h
  have e0 : D * p 3 * r 2 + (1 - ρ) * p 0 * r 0 - ρ * A * p 2 * r 3 = 0 := by
    have he := h 0 0 0 0 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have e1 : A * D * p 3 * r 2 + A * p 0 * r 0 - ρ * p 5 * r 5 = 0 := by
    have he := h 0 0 0 0 1 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have e3 : p 0 * r 3 + D * p 3 * r 4 - ρ * B * p 1 * r 0 = 0 := by
    have he := h 0 0 1 0 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have e5 : B * p 1 * r 6 - ρ * D * p 3 * r 0 - ρ * A * D * p 4 * r 3 = 0 := by
    have he := h 0 1 0 1 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have hr0 : r 0 ≠ 0 := by
    intro z0
    have z5 : r 5 = 0 := by
      apply cancel (hp 6)
      rw [z0] at f1
      linear_combination f1
    have z1 : r 1 = 0 := by
      apply cancel (hp 6)
      rw [z0] at f2
      linear_combination f2
    have z2 : r 2 = 0 := by
      apply cancel (mul_ne_zero (mul_ne_zero hA hD) (hp 3))
      rw [z0, z5] at e1
      linear_combination e1
    have z3 : r 3 = 0 := by
      apply cancel (mul_ne_zero (mul_ne_zero hρ hA) (hp 2))
      rw [z0, z2] at e0
      linear_combination -e0
    have z4 : r 4 = 0 := by
      apply cancel (mul_ne_zero hD (hp 3))
      rw [z0, z3] at e3
      linear_combination e3
    have z6 : r 6 = 0 := by
      apply cancel (mul_ne_zero hB (hp 1))
      rw [z0, z3] at e5
      linear_combination e5
    obtain ⟨i, hi⟩ := hr
    apply hi
    fin_cases i <;> assumption
  have hr5 : r 5 ≠ 0 := by
    intro hz
    apply (mul_ne_zero (mul_ne_zero hA (hp 1)) hr0)
    rw [hz] at f1
    linear_combination -f1
  have hr1 : r 1 ≠ 0 := by
    intro hz
    apply (mul_ne_zero (mul_ne_zero hD (hp 5)) hr0)
    rw [hz] at f2
    linear_combination -f2
  have hρ1 := rho_eq_one hB hC hD hρ p r h
    (mul_ne_zero (mul_ne_zero hr0 (hp 5)) hr5)
  subst ρ
  have hr2 := cancel (mul_ne_zero hr5 (hp 3)) (binary_from_fyb hA hB hC hD p r h)
  have hr3 : r 3 = 0 := by
    apply cancel (mul_ne_zero hA (hp 2))
    rw [hr2] at e0
    linear_combination -e0
  exact ⟨rfl, branchR_unique hA hB hC hD p r h hr2 hr3 (hp 0) hr0 hr1 hr5⟩

/-- Rigidity when R alone has full support. -/
theorem rigidity_of_full_R {K : Type*} [Field K] {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (p r : BinaryWeights K)
    (hp : NonzeroFace p) (hr : FullSupport r)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) ρ) :
    ρ = 1 ∧ p = branchPP (p 0) (p 1) (p 5) ∧
      r = branchPR A B C D (p 0) (p 1) (p 5) (r 0) := by
  obtain ⟨f1, f2, _⟩ := scalar_auxiliary_from_fyb hB hC hρ p r h
  have e1 : A * D * p 3 * r 2 + A * p 0 * r 0 - ρ * p 5 * r 5 = 0 := by
    have he := h 0 0 0 0 1 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have e2 : B * p 0 * r 5 - ρ * p 3 * r 0 - ρ * A * p 4 * r 3 = 0 := by
    have he := h 0 0 0 1 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have e4 : p 1 * r 1 - ρ * D * p 0 * r 0 - ρ * A * D * p 2 * r 3 = 0 := by
    have he := h 0 1 0 0 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have e5 : B * p 1 * r 6 - ρ * D * p 3 * r 0 - ρ * A * D * p 4 * r 3 = 0 := by
    have he := h 0 1 0 1 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  have hp6 : p 6 ≠ 0 := by
    intro z6
    have z1 : p 1 = 0 := by
      apply cancel (mul_ne_zero hA (hr 0))
      rw [z6] at f1
      linear_combination -f1
    have z5 : p 5 = 0 := by
      apply cancel (mul_ne_zero hD (hr 0))
      rw [z6] at f2
      linear_combination -f2
    have z0 : p 0 = 0 := by
      apply cancel (mul_ne_zero hD (mul_ne_zero hB (hr 5)))
      rw [z1] at e5
      linear_combination D * e2 - e5
    have z2 : p 2 = 0 := by
      apply cancel (mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hA) hD) (hr 3))
      rw [z0, z1] at e4
      linear_combination -e4
    have z3 : p 3 = 0 := by
      apply cancel (mul_ne_zero (mul_ne_zero hA hD) (hr 2))
      rw [z0, z5] at e1
      linear_combination e1
    have z4 : p 4 = 0 := by
      apply cancel (mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hA) hD) (hr 3))
      rw [z1, z3] at e5
      linear_combination -e5
    obtain ⟨i, hi⟩ := hp
    apply hi
    fin_cases i <;> assumption
  have hp1 : p 1 ≠ 0 := by
    intro hz
    apply (mul_ne_zero hp6 (hr 5))
    rw [hz] at f1
    linear_combination f1
  have hp5 : p 5 ≠ 0 := by
    intro hz
    apply (mul_ne_zero hp6 (hr 1))
    rw [hz] at f2
    linear_combination f2
  have hρ1 := rho_eq_one hB hC hD hρ p r h
    (mul_ne_zero (mul_ne_zero (hr 0) hp5) (hr 5))
  subst ρ
  have hp3 : p 3 = 0 := by
    apply cancel (mul_ne_zero (hr 5) (hr 2))
    have hc := binary_from_fyb hA hB hC hD p r h
    linear_combination hc
  have he := (extra_boundaries p r h).1
  have hp2 : p 2 = 0 := by
    apply cancel (mul_ne_zero hB (hr 5))
    rw [hp3] at he
    linear_combination he
  have hp0 : p 0 ≠ 0 := by
    intro hz
    apply (mul_ne_zero hp5 (hr 5))
    rw [hp3, hz] at e1
    linear_combination -e1
  exact ⟨rfl, branchP_unique hA hB hC hD p r h hp2 hp3 hp0 hp1 hp5 (hr 0)⟩

/-- The two implications of Proposition D.2. -/
def Conclusion {K : Type*} [Field K] (A B C D ρ : K) (p r : BinaryWeights K) : Prop :=
  (FullSupport p → ρ = 1 ∧ p = branchRP A B C D (p 0) (r 0) (r 1) (r 5) ∧
    r = branchRR (r 0) (r 1) (r 5)) ∧
  (FullSupport r → ρ = 1 ∧ p = branchPP (p 0) (p 1) (p 5) ∧
    r = branchPR A B C D (p 0) (p 1) (p 5) (r 0))

theorem rigidity {K : Type*} [Field K] {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (p r : BinaryWeights K)
    (hp : NonzeroFace p) (hr : NonzeroFace r)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) ρ) : Conclusion A B C D ρ p r :=
  ⟨fun hf => rigidity_of_full_P hA hB hC hD hρ p r hf hr h,
    fun hf => rigidity_of_full_R hA hB hC hD hρ p r hp hf h⟩

theorem rotate_nonzero {K : Type*} [Zero K] (p : BinaryWeights K)
    (h : NonzeroFace p) : NonzeroFace (rotateBinary p) := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact ⟨0, by simpa [rotateBinary] using hi⟩
  · exact ⟨2, by simpa [rotateBinary] using hi⟩
  · exact ⟨5, by simpa [rotateBinary] using hi⟩
  · exact ⟨1, by simpa [rotateBinary] using hi⟩
  · exact ⟨6, by simpa [rotateBinary] using hi⟩
  · exact ⟨3, by simpa [rotateBinary] using hi⟩
  · exact ⟨4, by simpa [rotateBinary] using hi⟩

/-- Cyclic version with the pure first face, expressed in rotated coordinates. -/
theorem rigidity_first {K : Type*} [Field K] {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (q r : BinaryWeights K)
    (hq : NonzeroFace q) (hr : NonzeroFace r)
    (h : FYB (binary (pureFace A B C D)) (binary q) (binary r) ρ) :
    Conclusion C A D B ρ (rotateBinary (rotateBinary r)) (rotateBinary q) := by
  have hc := binary_cyclic (pureFace A B C D) q r ρ h
  apply rigidity hC hA hD hB hρ _ _
    (rotate_nonzero _ (rotate_nonzero _ hr)) (rotate_nonzero _ hq)
  simpa only [rotate_pure] using hc

/-- Cyclic version with the pure last face. -/
theorem rigidity_last {K : Type*} [Field K] {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (p q : BinaryWeights K)
    (hp : NonzeroFace p) (hq : NonzeroFace q)
    (h : FYB (binary p) (binary q) (binary (pureFace A B C D)) ρ) :
    Conclusion B D A C ρ (rotateBinary (rotateBinary (rotateBinary q)))
      (rotateBinary (rotateBinary p)) := by
  have hc1 := binary_cyclic p q (pureFace A B C D) ρ h
  have hc2 := binary_cyclic (rotateBinary (rotateBinary (pureFace A B C D)))
    (rotateBinary p) (rotateBinary q) ρ hc1
  apply rigidity hB hD hA hC hρ _ _
    (rotate_nonzero _ (rotate_nonzero _ (rotate_nonzero _ hq)))
    (rotate_nonzero _ (rotate_nonzero _ hp))
  simpa only [rotate_pure] using hc2

end Paper.Rigidity
