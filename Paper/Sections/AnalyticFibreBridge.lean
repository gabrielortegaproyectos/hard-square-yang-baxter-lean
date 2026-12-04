import Paper.Sections.AnalyticObstruction
import Paper.Sections.HeightFibreBridge

namespace Paper.AnalyticObstruction

open Paper.FaceEquation Paper.Height

/-- Conditional bridge from normalized fibre probes to the analytic obstruction.
    The unconditional statement is `no_four_analytic_presentation`. -/
theorem no_staggered_family_from_probes {U : Set ℂ} (hU : IsPreconnected U)
    (W : ℂ → ℂ → Types ℂ)
    (hW : ∀ t i, AnalyticOnNhd ℂ (fun x : ℂ × ℂ => W x.1 x.2 t i) (U ×ˢ U))
    (localEq : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, ∃ ρ : ℂ, ρ ≠ 0 ∧
      staggered (W p q) (W p r) (W q r) (fun _ => ρ))
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U)
    (s : Bit → ℂ) (hs : ∀ t, s t ≠ 0)
    (w : Types ℂ)
    (middle : W p r = fun t i => s t * w t i)
    (z : ℂ) (hz : z ≠ 0)
    (empty : ∀ t, w t 0 = 1)
    (single : TwoCopies (siteWeight w) z)
    (down : TwoCopies (downWeight w) (z ^ 2))
    (up : TwoCopies (upWeight w) (z ^ 2)) : False := by
  obtain ⟨A, B, C, D, hcorners, _hactivity, hface⟩ :=
    normalized_pure_from_probes w z hz empty single down up
  have hpure : W p r =
      fun t i => s t * pureFace (A t) (B t) (C t) (D t) i := by
    funext t i
    calc
      W p r t i = s t * w t i :=
        congrArg (fun F : Types ℂ => F t i) middle
      _ = s t * pureFace (A t) (B t) (C t) (D t) i := by
        exact congrArg (fun F : Fin 7 → ℂ => s t * F i) (hface t)
  exact no_staggered_family_through_pure hU W hW localEq hp hr
    (fun t => (hcorners t).1) (fun t => (hcorners t).2.1)
    (fun t => (hcorners t).2.2.1) (fun t => (hcorners t).2.2.2) hs hpure

/-- Same conditional obstruction with the original four-height face equation. -/
theorem no_height_family_from_probes {U : Set ℂ} (hU : IsPreconnected U)
    (W : ℂ → ℂ → Types ℂ)
    (hW : ∀ t i, AnalyticOnNhd ℂ (fun x : ℂ × ℂ => W x.1 x.2 t i) (U ×ˢ U))
    (localEq : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, ∃ ρ : ℂ, ρ ≠ 0 ∧
      FYB (lift (W p q)) (lift (W p r)) (lift (W q r)) ρ)
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U)
    (s : Bit → ℂ) (hs : ∀ t, s t ≠ 0)
    (w : Types ℂ)
    (middle : W p r = fun t i => s t * w t i)
    (z : ℂ) (hz : z ≠ 0)
    (empty : ∀ t, w t 0 = 1)
    (single : TwoCopies (siteWeight w) z)
    (down : TwoCopies (downWeight w) (z ^ 2))
    (up : TwoCopies (upWeight w) (z ^ 2)) : False := by
  apply no_staggered_family_from_probes hU W hW ?_ hp hr s hs w middle
      z hz empty single down up
  intro u hu v hv q hq
  obtain ⟨ρ, hρ, he⟩ := localEq u hu v hv q hq
  exact ⟨ρ, hρ, (staggered_from_fyb_iff _ _ _ _).mp he⟩

end Paper.AnalyticObstruction
