import Paper.Sections.HeightFibres
import Paper.Sections.HeightPresentations

namespace Paper.Height

/-- The six normalized fibre-probe equations determine the staggered pure face.
    The deduction of the probes from a single even torus is in `HeightFibreTheorem`. -/
theorem normalized_pure_from_probes {K : Type*} [Field K] [CharZero K]
    (w : Fin 2 → Fin 7 → K) (z : K) (hz : z ≠ 0)
    (empty : ∀ t, w t 0 = 1)
    (single : TwoCopies (siteWeight w) z)
    (down : TwoCopies (downWeight w) (z ^ 2))
    (up : TwoCopies (upWeight w) (z ^ 2)) :
    ∃ A B C D : Fin 2 → K,
      (∀ t, A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0 ∧ D t ≠ 0) ∧
      (∀ t, A t * B (1 - t) * C (1 - t) * D t = z) ∧
      (∀ t, w t = ![1, D t, C t, B t, B t * C t, A t, A t * D t]) := by
  let A : Fin 2 → K := fun t => w t 5
  let B : Fin 2 → K := fun t => w t 3
  let C : Fin 2 → K := fun t => w t 2
  let D : Fin 2 → K := fun t => w t 1
  have hr := fibre_probe_rigidity w z hz empty single down up
  refine ⟨A, B, C, D, ?_, ?_, ?_⟩
  · intro t
    exact ⟨(hr t).2.2.2 5, (hr t).2.2.2 3, (hr t).2.2.2 2,
      (hr t).2.2.2 1⟩
  · intro t
    exact (hr t).1
  · intro t
    funext i
    fin_cases i
    · simpa [A, B, C, D] using empty t
    · rfl
    · rfl
    · rfl
    · simpa [A, B, C, D] using (hr t).2.2.1
    · rfl
    · simpa [A, B, C, D] using (hr t).2.1

/-- The sufficiency direction of staggered presentations, expressed using
    arbitrary finite corner permutations and total occupation number. -/
theorem corner_product_activity {V K : Type*} [Fintype V] [CommMonoid K]
    (b c d : V ≃ V) (π : V → Fin 2)
    (hb : ∀ v, π (b v) = 1 - π v)
    (hc : ∀ v, π (c v) = 1 - π v)
    (hd : ∀ v, π (d v) = π v)
    (s A B C D : Fin 2 → K) (z : K) (x : V → ℕ)
    (hactivity : ∀ t, A t * B (1 - t) * C (1 - t) * D t = z) :
    (∏ v, s (π v) * A (π v) ^ x v * B (π v) ^ x (b v) *
      C (π v) ^ x (c v) * D (π v) ^ x (d v)) =
    (∏ v, s (π v)) * z ^ (∑ v, x v) := by
  classical
  have hpowers (S : Finset V) :
      (∏ v ∈ S, z ^ x v) = z ^ (∑ v ∈ S, x v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [ha, ih, pow_add]
  rw [corner_product b c d π hb hc hd s A B C D x]
  simp_rw [hactivity]
  exact congrArg (fun q => (∏ v, s (π v)) * q) (hpowers Finset.univ)

end Paper.Height
