import Paper.Sections.NearFullUniqueP

namespace Paper.NearFullSupport

open Paper.FaceEquation

/-- A tagged third position is nonzero when two distinct zero positions already
    exhaust the finite zero set. -/
private theorem nonzero_third {K : Type*} [Field K]
    (p r : BinaryWeights K)
    (hcard : (zeroPositions p r).card = 2)
    (i j k : AuxiliaryIndex)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : auxiliary p r i = 0)
    (hj : auxiliary p r j = 0) :
    auxiliary p r k ≠ 0 := by
  intro hk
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

/-- The entire uniqueness/necessity direction of Theorem D.1:
    at least two of the fourteen entries vanish, and when exactly two
    vanish the full parameterization is one of (D.1), (D.2).
    The converse of both branches is proved separately by the full FYB
    theorems branchR_satisfies_fyb and branchP_satisfies_fyb. -/
theorem near_full_support_complete {K : Type*} [Field K] {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1) :
    2 ≤ (zeroPositions p r).card ∧
    ((zeroPositions p r).card = 2 →
      ((p = branchRP A B C D (p 0) (r 0) (r 1) (r 5) ∧
        r = branchRR (r 0) (r 1) (r 5)) ∨
       (p = branchPP (p 0) (p 1) (p 5) ∧
        r = branchPR A B C D (p 0) (p 1) (p 5) (r 0)))) := by
  constructor
  · exact at_least_two_zeros hA hB hC hD p r h
  · intro hcard
    rcases exactly_two_zero_pattern hA hB hC hD p r h hcard with
      ⟨hp2,hp3⟩ | ⟨hr2,hr3⟩
    · have hfree : ∀ k : AuxiliaryIndex,
          k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → auxiliary p r k ≠ 0 := by
        intro k hk2 hk3
        exact nonzero_third p r hcard (Sum.inl 2) (Sum.inl 3) k
          (by decide) (Ne.symm hk2) (Ne.symm hk3)
          (by simpa [auxiliary] using hp2)
          (by simpa [auxiliary] using hp3)
      have hp0 : p 0 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inl 0) (by decide) (by decide)
      have hp1 : p 1 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inl 1) (by decide) (by decide)
      have hp5 : p 5 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inl 5) (by decide) (by decide)
      have hr0 : r 0 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inr 0) (by decide) (by decide)
      exact Or.inr (branchP_unique hA hB hC hD p r h hp2 hp3 hp0 hp1 hp5 hr0)
    · have hfree : ∀ k : AuxiliaryIndex,
          k ≠ Sum.inr 2 → k ≠ Sum.inr 3 → auxiliary p r k ≠ 0 := by
        intro k hk2 hk3
        exact nonzero_third p r hcard (Sum.inr 2) (Sum.inr 3) k
          (by decide) (Ne.symm hk2) (Ne.symm hk3)
          (by simpa [auxiliary] using hr2)
          (by simpa [auxiliary] using hr3)
      have hp0 : p 0 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inl 0) (by decide) (by decide)
      have hr0 : r 0 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inr 0) (by decide) (by decide)
      have hr1 : r 1 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inr 1) (by decide) (by decide)
      have hr5 : r 5 ≠ 0 := by
        simpa [auxiliary] using hfree (Sum.inr 5) (by decide) (by decide)
      exact Or.inl (branchR_unique hA hB hC hD p r h hr2 hr3 hp0 hr0 hr1 hr5)

end Paper.NearFullSupport
