import Paper.Sections.FaceEquation
import Paper.Sections.AnalyticSlices

namespace Paper.AnalyticObstruction

open Paper.FaceEquation Paper.AnalyticSlices

/-- Local obstruction on the two staggered types, allowing independent nonzero corner factors. -/
theorem no_staggered_family_through_pure {U : Set ℂ} (hU : IsPreconnected U)
    (W : ℂ → ℂ → Types ℂ)
    (hW : ∀ t i, AnalyticOnNhd ℂ (fun x : ℂ × ℂ => W x.1 x.2 t i) (U ×ˢ U))
    (localEq : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, ∃ ρ : ℂ, ρ ≠ 0 ∧
      staggered (W p q) (W p r) (W q r) (fun _ => ρ))
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U) {A B C D s : Bit → ℂ}
    (hA : ∀ t, A t ≠ 0) (hB : ∀ t, B t ≠ 0) (hC : ∀ t, C t ≠ 0)
    (hD : ∀ t, D t ≠ 0) (hs : ∀ t, s t ≠ 0)
    (middle : W p r = fun t i => s t * pureFace (A t) (B t) (C t) (D t) i) : False := by
  have hprod (q : ℂ) (hq : q ∈ U) : W q r 0 5 * W p q 0 2 * W q r 0 3 = 0 := by
    obtain ⟨ρ, hn, he⟩ := localEq p hp q hq r hr
    rw [middle] at he
    exact a4_from_staggered hA hB hC hD hs hn _ _ he 0
  have left := fixedLeft (hW 0 2) hp
  have right5 := fixedRight (hW 0 5) hr
  have right3 := fixedRight (hW 0 3) hr
  have hz (q : ℂ) (hq : q ∈ U) : W p q 0 2 * (W q r 0 5 * W q r 0 3) = 0 := by
    linear_combination hprod q hq
  rcases left.eq_zero_or_eq_zero_of_mul_eq_zero (right5.mul right3) hz hU with h | h
  · have e := h r hr
    simp [middle, pureFace, hs, hC] at e
  · have e := h p hp
    simp [middle, pureFace, hs, hA, hB] at e

theorem no_binary_family_through_pure {U : Set ℂ} (hU : IsPreconnected U)
    (W : ℂ → ℂ → BinaryWeights ℂ)
    (hW : ∀ i, AnalyticOnNhd ℂ (fun x : ℂ × ℂ => W x.1 x.2 i) (U ×ˢ U))
    (localEq : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, ∃ ρ : ℂ, ρ ≠ 0 ∧
      FYB (binary (W p q)) (binary (W p r)) (binary (W q r)) ρ)
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U) {A B C D s : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hs : s ≠ 0)
    (middle : W p r = fun i => s * pureFace A B C D i) : False :=
  no_staggered_family_through_pure hU (fun u v _ => W u v) (fun _ i => hW i)
    (by
      intro u hu v hv w hw
      obtain ⟨ρ, hn, he⟩ := localEq u hu v hv w hw
      exact ⟨ρ, hn, fun _ => he⟩) hp hr (fun _ => hA) (fun _ => hB)
    (fun _ => hC) (fun _ => hD) (fun _ => hs) (by simp [middle])

theorem no_height_family_through_pure {U : Set ℂ} (hU : IsPreconnected U)
    (W : ℂ → ℂ → Types ℂ)
    (hW : ∀ t i, AnalyticOnNhd ℂ (fun x : ℂ × ℂ => W x.1 x.2 t i) (U ×ˢ U))
    (localEq : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, ∃ ρ : ℂ, ρ ≠ 0 ∧
      FYB (lift (W p q)) (lift (W p r)) (lift (W q r)) ρ)
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U) {A B C D s : Bit → ℂ}
    (hA : ∀ t, A t ≠ 0) (hB : ∀ t, B t ≠ 0) (hC : ∀ t, C t ≠ 0)
    (hD : ∀ t, D t ≠ 0) (hs : ∀ t, s t ≠ 0)
    (middle : W p r = fun t i => s t * pureFace (A t) (B t) (C t) (D t) i) : False := by
  apply no_staggered_family_through_pure hU W hW _ hp hr hA hB hC hD hs middle
  intro u hu v hv w hw
  obtain ⟨ρ, hn, he⟩ := localEq u hu v hv w hw
  exact ⟨ρ, hn, (staggered_from_fyb_iff _ _ _ _).mp he⟩

end Paper.AnalyticObstruction
