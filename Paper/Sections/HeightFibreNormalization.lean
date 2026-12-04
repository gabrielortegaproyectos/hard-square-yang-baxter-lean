import Paper.Prelude

namespace Paper.Height

/-- The empty-configuration fibre equation forces the two empty-face
    weights to be nonzero when the torus has a positive number of both types. -/
theorem empty_pair_nonzero {K : Type*} [Field K]
    (s : Fin 2 → K) (n : ℕ) (hn : n ≠ 0)
    {c : K} (hc : c ≠ 0)
    (he : (2 : K) * (s 0 * s 1) ^ n = c) :
    s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have hpair : s 0 * s 1 ≠ 0 := by
    intro hzero
    have hpow : (s 0 * s 1) ^ n = 0 := by
      rw [hzero]
      exact zero_pow hn
    rw [hpow, mul_zero] at he
    exact hc he.symm
  constructor
  · intro hzero
    apply hpair
    rw [hzero, zero_mul]
  · intro hzero
    apply hpair
    rw [hzero, mul_zero]

/-- Divide both types by their respective empty-face weights. This step
    assumes nonzero empty faces, which the previous lemma derives from the torus. -/
theorem normalize_staggered_face {K : Type*} [Field K]
    (W : Fin 2 → Fin 7 → K) (h0 : ∀ t, W t 0 ≠ 0) :
    ∃ s : Fin 2 → K, ∃ w : Fin 2 → Fin 7 → K,
      (∀ t, s t ≠ 0) ∧ (∀ t, w t 0 = 1) ∧
      (∀ t i, W t i = s t * w t i) ∧
      (∀ t i, w t i = W t i / s t) := by
  let s : Fin 2 → K := fun t => W t 0
  let w : Fin 2 → Fin 7 → K := fun t i => W t i / W t 0
  refine ⟨s, w, h0, ?_, ?_, ?_⟩
  · intro t
    change W t 0 / W t 0 = 1
    exact div_self (h0 t)
  · intro t i
    change W t i = W t 0 * (W t i / W t 0)
    field_simp [h0 t]
  · intro t i
    rfl

end Paper.Height
