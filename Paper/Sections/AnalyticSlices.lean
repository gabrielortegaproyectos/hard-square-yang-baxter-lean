import Paper.Prelude

namespace Paper.AnalyticSlices

/-- Restriction of a jointly analytic coordinate of a face family to its second rapidity. -/
theorem fixedLeft {U : Set ℂ} {F : ℂ × ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (U ×ˢ U)) {p : ℂ} (hp : p ∈ U) :
    AnalyticOnNhd ℂ (fun q => F (p, q)) U := by
  intro q hq
  exact (hF (p, q) ⟨hp, hq⟩).comp₂
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => p) q)
    (analyticAt_id : AnalyticAt ℂ (fun t : ℂ => t) q)

/-- Restriction of a jointly analytic coordinate of a face family to its first rapidity. -/
theorem fixedRight {U : Set ℂ} {F : ℂ × ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (U ×ˢ U)) {r : ℂ} (hr : r ∈ U) :
    AnalyticOnNhd ℂ (fun q => F (q, r)) U := by
  intro q hq
  exact (hF (q, r) ⟨hq, hr⟩).comp₂
    (analyticAt_id : AnalyticAt ℂ (fun t : ℂ => t) q)
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => r) q)

/-- The two factors can have known nonzero values at different points of the domain. -/
theorem no_zero_product {U : Set ℂ} (hU : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U) (hfR : f r ≠ 0) (hgP : g p ≠ 0)
    (hfg : ∀ q ∈ U, f q * g q = 0) : False := by
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hg hfg hU with h | h
  · exact hfR (h r hr)
  · exact hgP (h p hp)

end Paper.AnalyticSlices
