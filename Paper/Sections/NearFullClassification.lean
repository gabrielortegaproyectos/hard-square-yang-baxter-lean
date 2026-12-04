import Paper.Sections.NearFullBranches

namespace Paper.NearFullSupport

open Paper.FaceEquation
open Paper.Support

/-- A finite zero set with cardinality two cannot contain three different
    tagged coefficients. -/
private theorem not_three_zero {K : Type*} [Field K]
    (p r : BinaryWeights K)
    (hcard : (zeroPositions p r).card = 2)
    (i j k : AuxiliaryIndex)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : auxiliary p r i = 0)
    (hj : auxiliary p r j = 0)
    (hk : auxiliary p r k = 0) : False := by
  classical
  have hsub : ({i,j,k} : Finset AuxiliaryIndex) ⊆ zeroPositions p r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [zeroPositions, hi]
    · simp [zeroPositions, hj]
    · simp [zeroPositions, hk]
  have hc3 : ({i,j,k} : Finset AuxiliaryIndex).card = 3 := by
    simp [hij, hik, hjk]
  have hle := Finset.card_le_card hsub
  rw [hc3, hcard] at hle
  omega

/-- Exactly two zero entries must occur on the same face and at indices 2,3.
    This is the support-pattern part of Theorem D.1; the algebraic
    classification of the remaining coefficients is in `NearFullComplete`. -/
theorem exactly_two_zero_pattern {K : Type*} [Field K] {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1)
    (hcard : (zeroPositions p r).card = 2) :
    (p 2 = 0 ∧ p 3 = 0) ∨ (r 2 = 0 ∧ r 3 = 0) := by
  have hcertificate := FaceEquation.binary_from_fyb hA hB hC hD p r h
  have hF1 := (Support.scalar_auxiliary_from_fyb hB hC (by simp) p r h).1
  obtain ⟨hb8a, hb8b⟩ := extra_boundaries p r h
  by_cases hr5 : r 5 = 0
  · have hpr0 : p 1 * r 0 = 0 := by
      have hs : A * (p 1 * r 0) = 0 := by
        rw [hr5] at hF1
        linear_combination -hF1
      exact (mul_eq_zero.mp hs).resolve_left hA
    have e5 := h 0 0 0 1 0 1
    have e6 := h 0 1 0 1 0 1
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at e5 e6
    have he3 : p 6 * r 6 - D * p 5 * r 5 = 0 := by
      have hmult : (B * C) * (p 6 * r 6 - D * p 5 * r 5) = 0 := by
        linear_combination e6 - D * e5
      exact (mul_eq_zero.mp hmult).resolve_left (mul_ne_zero hB hC)
    have hprod : p 6 * r 6 = 0 := by
      rw [hr5] at he3
      linear_combination he3
    rcases mul_eq_zero.mp hpr0 with hp1 | hr0
    · rcases mul_eq_zero.mp hprod with hp6 | hr6
      · exact (not_three_zero p r hcard (Sum.inr 5) (Sum.inl 1) (Sum.inl 6)
          (by decide) (by decide) (by decide)
          (by simpa [auxiliary] using hr5)
          (by simpa [auxiliary] using hp1)
          (by simpa [auxiliary] using hp6)).elim
      · exact (not_three_zero p r hcard (Sum.inr 5) (Sum.inl 1) (Sum.inr 6)
          (by decide) (by decide) (by decide)
          (by simpa [auxiliary] using hr5)
          (by simpa [auxiliary] using hp1)
          (by simpa [auxiliary] using hr6)).elim
    · rcases mul_eq_zero.mp hprod with hp6 | hr6
      · exact (not_three_zero p r hcard (Sum.inr 5) (Sum.inr 0) (Sum.inl 6)
          (by decide) (by decide) (by decide)
          (by simpa [auxiliary] using hr5)
          (by simpa [auxiliary] using hr0)
          (by simpa [auxiliary] using hp6)).elim
      · exact (not_three_zero p r hcard (Sum.inr 5) (Sum.inr 0) (Sum.inr 6)
          (by decide) (by decide) (by decide)
          (by simpa [auxiliary] using hr5)
          (by simpa [auxiliary] using hr0)
          (by simpa [auxiliary] using hr6)).elim
  · by_cases hp3 : p 3 = 0
    · have hb : B * (p 2 * r 5) = 0 := by
        rw [hp3] at hb8a
        linear_combination hb8a
      have hp2 : p 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hB)).resolve_right hr5
      exact Or.inl ⟨hp2,hp3⟩
    · have hr2 : r 2 = 0 :=
        (mul_eq_zero.mp hcertificate).resolve_left (mul_ne_zero hr5 hp3)
      have hs : C * (p 5 * r 3) = 0 := by
        rw [hr2] at hb8b
        linear_combination hb8b
      have hprod : p 5 * r 3 = 0 := (mul_eq_zero.mp hs).resolve_left hC
      rcases mul_eq_zero.mp hprod with hp5 | hr3
      · have he := h 0 0 0 0 1 0
        simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
        have hs0 : A * (p 0 * r 0) = 0 := by
          rw [hr2,hp5] at he
          linear_combination he
        have hpr0 : p 0 * r 0 = 0 := (mul_eq_zero.mp hs0).resolve_left hA
        rcases mul_eq_zero.mp hpr0 with hp0 | hr0
        · exact (not_three_zero p r hcard (Sum.inr 2) (Sum.inl 5) (Sum.inl 0)
            (by decide) (by decide) (by decide)
            (by simpa [auxiliary] using hr2)
            (by simpa [auxiliary] using hp5)
            (by simpa [auxiliary] using hp0)).elim
        · exact (not_three_zero p r hcard (Sum.inr 2) (Sum.inl 5) (Sum.inr 0)
            (by decide) (by decide) (by decide)
            (by simpa [auxiliary] using hr2)
            (by simpa [auxiliary] using hp5)
            (by simpa [auxiliary] using hr0)).elim
      · exact Or.inr ⟨hr2,hr3⟩

end Paper.NearFullSupport
