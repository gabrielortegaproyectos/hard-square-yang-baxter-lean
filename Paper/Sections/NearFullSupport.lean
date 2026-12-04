import Paper.Sections.Support

namespace Paper.NearFullSupport

open Paper.FaceEquation
open Paper.Support

/-- The fourteen entries are indexed by the disjoint union of the seven
    P-entries and seven R-entries. In particular p_i and r_i are distinct. -/
abbrev AuxiliaryIndex := Fin 7 ⊕ Fin 7

def auxiliary {K : Type*} (p r : BinaryWeights K) : AuxiliaryIndex → K
  | Sum.inl i => p i
  | Sum.inr i => r i

noncomputable def zeroPositions {K : Type*} [Zero K]
    (p r : BinaryWeights K) : Finset AuxiliaryIndex := by
  classical
  exact Finset.univ.filter (fun i => auxiliary p r i = 0)

/-- The two extra boundaries (D.3) in the proof of Theorem D.1. -/
theorem extra_boundaries {K : Type*} [Field K] {A B C D : K}
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1) :
    B * p 2 * r 5 - C * p 3 * r 1 = 0 ∧
    C * p 5 * r 3 - B * p 1 * r 2 = 0 := by
  have e1 := h 1 0 0 1 0 0
  have e2 := h 0 0 1 0 0 1
  simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at e1 e2
  constructor
  · linear_combination e1
  · linear_combination e2

/-- We can exhibit two zero weights at different tagged positions. This is
    stronger than merely showing that some one of fourteen entries vanishes. -/
theorem two_distinct_zeros {K : Type*} [Field K] {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1) :
    ∃ i j : AuxiliaryIndex, i ≠ j ∧
      auxiliary p r i = 0 ∧ auxiliary p r j = 0 := by
  have hcertificate := FaceEquation.binary_from_fyb hA hB hC hD p r h
  have hF1 := (Support.scalar_auxiliary_from_fyb hB hC (by simp) p r h).1
  obtain ⟨hb8a, hb8b⟩ := extra_boundaries p r h
  by_cases hr5 : r 5 = 0
  · have hab : A * (p 1 * r 0) = 0 := by
      rw [hr5] at hF1
      linear_combination -hF1
    have hprod : p 1 * r 0 = 0 := (mul_eq_zero.mp hab).resolve_left hA
    rcases mul_eq_zero.mp hprod with hp1 | hr0
    · refine ⟨Sum.inr 5, Sum.inl 1, by decide, ?_, ?_⟩
      · simpa [auxiliary] using hr5
      · simpa [auxiliary] using hp1
    · refine ⟨Sum.inr 5, Sum.inr 0, by decide, ?_, ?_⟩
      · simpa [auxiliary] using hr5
      · simpa [auxiliary] using hr0
  · by_cases hp3 : p 3 = 0
    · have hab : B * (p 2 * r 5) = 0 := by
        rw [hp3] at hb8a
        linear_combination hb8a
      have hprod : p 2 * r 5 = 0 := (mul_eq_zero.mp hab).resolve_left hB
      have hp2 : p 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hr5
      refine ⟨Sum.inl 2, Sum.inl 3, by decide, ?_, ?_⟩
      · simpa [auxiliary] using hp2
      · simpa [auxiliary] using hp3
    · have hr2 : r 2 = 0 :=
        (mul_eq_zero.mp hcertificate).resolve_left (mul_ne_zero hr5 hp3)
      have hab : C * (p 5 * r 3) = 0 := by
        rw [hr2] at hb8b
        linear_combination hb8b
      have hprod : p 5 * r 3 = 0 := (mul_eq_zero.mp hab).resolve_left hC
      rcases mul_eq_zero.mp hprod with hp5 | hr3
      · have he := h 0 0 0 0 1 0
        simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
        have hab0 : A * (p 0 * r 0) = 0 := by
          rw [hr2, hp5] at he
          linear_combination he
        have hprod0 : p 0 * r 0 = 0 := (mul_eq_zero.mp hab0).resolve_left hA
        rcases mul_eq_zero.mp hprod0 with hp0 | hr0
        · refine ⟨Sum.inl 5, Sum.inl 0, by decide, ?_, ?_⟩
          · simpa [auxiliary] using hp5
          · simpa [auxiliary] using hp0
        · refine ⟨Sum.inl 5, Sum.inr 0, by decide, ?_, ?_⟩
          · simpa [auxiliary] using hp5
          · simpa [auxiliary] using hr0
      · refine ⟨Sum.inr 2, Sum.inr 3, by decide, ?_, ?_⟩
        · simpa [auxiliary] using hr2
        · simpa [auxiliary] using hr3

/-- First clause of Theorem D.1: at least two of the fourteen auxiliary
    entries vanish, counting the two different faces separately. -/
theorem at_least_two_zeros {K : Type*} [Field K] {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1) :
    2 ≤ (zeroPositions p r).card := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := two_distinct_zeros hA hB hC hD p r h
  have hsub : ({i,j} : Finset AuxiliaryIndex) ⊆ zeroPositions p r := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [zeroPositions, hi]
    · simp [zeroPositions, hj]
  have hcard : ({i,j} : Finset AuxiliaryIndex).card = 2 := by
    simp [hij]
  have hc := Finset.card_le_card hsub
  rw [hcard] at hc
  exact hc

end Paper.NearFullSupport
