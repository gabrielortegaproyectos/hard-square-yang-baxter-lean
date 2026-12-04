import Paper.Prelude

namespace Paper.Height

/-- The horizontal footprints of two translated diagonal pairs in a torus
    of even side L ≥ 6 are disjoint. The first footprint occupies columns
    L-1, 0, 1; its translate by 3e₁-e₂ occupies columns 2, 3, 4.
    This is a geometric separation lemma; it does not evaluate face weights. -/
theorem distant_diagonal_columns_disjoint (L : ℕ) (hL : 6 ≤ L) :
    Disjoint
      ({(⟨L - 1, by omega⟩ : Fin L), ⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin L))
      ({(⟨2, by omega⟩ : Fin L), ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin L)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with h | h | h <;> rcases hj with k | k | k
  all_goals
    have h₁ := congrArg Fin.val h
    have h₂ := congrArg Fin.val k
    dsimp at h₁ h₂
    omega

end Paper.Height
