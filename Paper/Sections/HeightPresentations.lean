import Paper.Prelude

namespace Paper.Height

private theorem flip_flip (t : Fin 2) : 1 - (1 - t) = t := by
  fin_cases t <;> decide

/-- Reindex the four corner factors by the three geometric permutations.
    This is the combinatorial (sufficiency) part of Proposition B.1. -/
theorem corner_product {V K : Type*} [Fintype V] [CommMonoid K]
    (b c d : V ≃ V) (π : V → Fin 2)
    (hb : ∀ v, π (b v) = 1 - π v) (hc : ∀ v, π (c v) = 1 - π v)
    (hd : ∀ v, π (d v) = π v)
    (s A B C D : Fin 2 → K) (x : V → ℕ) :
    (∏ v, s (π v) * A (π v) ^ x v * B (π v) ^ x (b v) *
      C (π v) ^ x (c v) * D (π v) ^ x (d v)) =
    (∏ v, s (π v)) * ∏ v,
      (A (π v) * B (1 - π v) * C (1 - π v) * D (π v)) ^ x v := by
  classical
  have hB : (∏ v, B (π v) ^ x (b v)) =
      ∏ v, B (1 - π v) ^ x v := by
    calc
      _ = ∏ v, B (1 - π (b v)) ^ x (b v) := by
        apply Finset.prod_congr rfl
        intro v _
        rw [hb v, flip_flip]
      _ = _ := Equiv.prod_comp b (fun v => B (1 - π v) ^ x v)
  have hC : (∏ v, C (π v) ^ x (c v)) =
      ∏ v, C (1 - π v) ^ x v := by
    calc
      _ = ∏ v, C (1 - π (c v)) ^ x (c v) := by
        apply Finset.prod_congr rfl
        intro v _
        rw [hc v, flip_flip]
      _ = _ := Equiv.prod_comp c (fun v => C (1 - π v) ^ x v)
  have hD : (∏ v, D (π v) ^ x (d v)) =
      ∏ v, D (π v) ^ x v := by
    calc
      _ = ∏ v, D (π (d v)) ^ x (d v) := by
        apply Finset.prod_congr rfl
        intro v _
        rw [hd v]
      _ = _ := Equiv.prod_comp d (fun v => D (π v) ^ x v)
  calc
    _ = (∏ v, s (π v)) * (∏ v, A (π v) ^ x v) *
        (∏ v, B (π v) ^ x (b v)) *
        (∏ v, C (π v) ^ x (c v)) *
        (∏ v, D (π v) ^ x (d v)) := by
          simp only [Finset.prod_mul_distrib]
    _ = (∏ v, s (π v)) * (∏ v, A (π v) ^ x v) *
        (∏ v, B (1 - π v) ^ x v) *
        (∏ v, C (1 - π v) ^ x v) *
        (∏ v, D (π v) ^ x v) := by rw [hB, hC, hD]
    _ = (∏ v, s (π v)) * ∏ v,
        (A (π v) * B (1 - π v) * C (1 - π v) * D (π v)) ^ x v := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          ac_rfl

end Paper.Height
