import Paper.Prelude

namespace Paper.Height

/-- Two lifts of a pattern and of two distant copies of that pattern. -/
def TwoCopies {K : Type*} [CommRing K] (a : Fin 2 → K) (v : K) : Prop :=
  a 0 + a 1 = 2 * v ∧ a 0 ^ 2 + a 1 ^ 2 = 2 * v ^ 2

/-- Rigidity of the two fibre weights, valid in characteristic zero. -/
theorem twoCopies_unique {K : Type*} [Field K] [CharZero K]
    (a : Fin 2 → K) (v : K) (h : TwoCopies a v) : ∀ t, a t = v := by
  rcases h with ⟨h1, h2⟩
  have hs : (a 0 - a 1) ^ 2 = 0 := by
    linear_combination (2 : K) * h2 - (a 0 + a 1 + 2 * v) * h1
  have hdiff : a 0 - a 1 = 0 := by
    by_contra hne
    exact (pow_ne_zero 2 hne) hs
  have heq : a 0 = a 1 := sub_eq_zero.mp hdiff
  have h0 : a 0 = v := by
    have htwo : (2 : K) * (a 0 - v) = 0 := by
      calc
        _ = a 0 + a 1 - 2 * v := by rw [← heq]; ring
        _ = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left (by norm_num))
  intro t
  fin_cases t
  · exact h0
  · exact heq.symm.trans h0

/-- One isolated occupied vertex in a lift of a hard-square configuration. -/
def siteWeight {K : Type*} [CommRing K] (w : Fin 2 → Fin 7 → K) (t : Fin 2) : K :=
  w t 5 * w (1 - t) 3 * w (1 - t) 2 * w t 1

/-- The diagonal joining the first and fourth corners of a face. -/
def downWeight {K : Type*} [CommRing K] (w : Fin 2 → Fin 7 → K) (t : Fin 2) : K :=
  w t 6 * (w t 5 * w t 1) * (w (1 - t) 3 * w (1 - t) 2) ^ 2

/-- The diagonal joining the second and third corners of a face. -/
def upWeight {K : Type*} [CommRing K] (w : Fin 2 → Fin 7 → K) (t : Fin 2) : K :=
  w t 4 * (w t 3 * w t 2) * (w (1 - t) 5 * w (1 - t) 1) ^ 2

private theorem flip_flip (t : Fin 2) : 1 - (1 - t) = t := by
  fin_cases t <;> decide

/-- Algebraic conclusion of the three isolated fibre probes and their
    distant disjoint copies. The construction on a torus is in `HeightProbeGeometry`. -/
theorem fibre_probe_rigidity {K : Type*} [Field K] [CharZero K]
    (w : Fin 2 → Fin 7 → K) (z : K) (hz : z ≠ 0)
    (empty : ∀ t, w t 0 = 1)
    (single : TwoCopies (siteWeight w) z)
    (down : TwoCopies (downWeight w) (z ^ 2))
    (up : TwoCopies (upWeight w) (z ^ 2)) :
    ∀ t, siteWeight w t = z ∧ w t 6 = w t 5 * w t 1 ∧
      w t 4 = w t 3 * w t 2 ∧ ∀ i, w t i ≠ 0 := by
  have hsite : ∀ t, siteWeight w t = z := twoCopies_unique _ _ single
  have hdown : ∀ t, downWeight w t = z ^ 2 := twoCopies_unique _ _ down
  have hup : ∀ t, upWeight w t = z ^ 2 := twoCopies_unique _ _ up
  have hn (t : Fin 2) : w t 5 ≠ 0 ∧ w t 1 ≠ 0 ∧ w t 3 ≠ 0 ∧ w t 2 ≠ 0 := by
    have ht : siteWeight w t ≠ 0 := by rw [hsite t]; exact hz
    have hu : siteWeight w (1 - t) ≠ 0 := by rw [hsite (1 - t)]; exact hz
    simp only [siteWeight, mul_ne_zero_iff] at ht hu
    rw [flip_flip] at hu
    exact ⟨ht.1.1.1, ht.2, hu.1.1.2, hu.1.2⟩
  have h6 (t : Fin 2) : w t 6 = w t 5 * w t 1 := by
    have he : downWeight w t = (siteWeight w t) ^ 2 := by
      rw [hdown t, hsite t]
    have hzero : (w t 6 - w t 5 * w t 1) *
        ((w t 5 * w t 1) * (w (1 - t) 3 * w (1 - t) 2) ^ 2) = 0 := by
      dsimp [downWeight, siteWeight] at he
      linear_combination he
    have hfactor : (w t 5 * w t 1) * (w (1 - t) 3 * w (1 - t) 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hn t).1 (hn t).2.1)
        (pow_ne_zero 2 (mul_ne_zero (hn (1 - t)).2.2.1 (hn (1 - t)).2.2.2))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hfactor)
  have h4 (t : Fin 2) : w t 4 = w t 3 * w t 2 := by
    have he : upWeight w t = (siteWeight w (1 - t)) ^ 2 := by
      rw [hup t, hsite (1 - t)]
    have hzero : (w t 4 - w t 3 * w t 2) *
        ((w t 3 * w t 2) * (w (1 - t) 5 * w (1 - t) 1) ^ 2) = 0 := by
      dsimp [upWeight, siteWeight] at he
      rw [flip_flip] at he
      linear_combination he
    have hfactor : (w t 3 * w t 2) * (w (1 - t) 5 * w (1 - t) 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hn t).2.2.1 (hn t).2.2.2)
        (pow_ne_zero 2 (mul_ne_zero (hn (1 - t)).1 (hn (1 - t)).2.1))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hfactor)
  intro t
  refine ⟨hsite t, h6 t, h4 t, ?_⟩
  intro i
  fin_cases i
  · simp [empty t]
  · exact (hn t).2.1
  · exact (hn t).2.2.2
  · exact (hn t).2.2.1
  · change w t 4 ≠ 0
    rw [h4 t]
    exact mul_ne_zero (hn t).2.2.1 (hn t).2.2.2
  · exact (hn t).1
  · change w t 6 ≠ 0
    rw [h6 t]
    exact mul_ne_zero (hn t).1 (hn t).2.1

end Paper.Height
