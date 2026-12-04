import Paper.Sections.InversionDegeneracy

namespace Paper.BaxterSurface

open Paper.InversionDegeneracy
open Filter Topology

/-- The polynomial meets the pure hard-square line only at zero activity. -/
theorem pure_line {K : Type*} [Field K] (z : K) :
    baxterF z 1 1 = 0 ↔ z = 0 := by
  rw [baxter_Y_one]
  simp

/-- The limiting assertion of Remark 3.6, for any filter and normed field
    (in particular complex sequences). No convergence of the activity is assumed. -/
theorem activity_tendsto_zero {ι K : Type*} [NormedField K]
    {l : Filter ι} (z X Y : ι → K)
    (hX : Tendsto X l (𝓝 1)) (hY : Tendsto Y l (𝓝 1))
    (hF : ∀ᶠ i in l, baxterF (z i) (X i) (Y i) = 0) :
    Tendsto z l (𝓝 0) := by
  have hconst : Tendsto (fun _ : ι => (1 : K)) l (𝓝 1) :=
    tendsto_const_nhds
  have hnum : Tendsto (fun i => (X i - 1) * (Y i - 1)) l (𝓝 (0 : K)) := by
    simpa only [sub_self, zero_mul] using (hX.sub hconst).mul (hY.sub hconst)
  have hden : Tendsto (fun i => X i * Y i * (X i * Y i - X i - Y i))
      l (𝓝 (-1 : K)) := by
    simpa only [one_mul, sub_self, zero_sub] using
      (hX.mul hY).mul (((hX.mul hY).sub hX).sub hY)
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hquot : Tendsto
      (fun i => (X i - 1) * (Y i - 1) /
        (X i * Y i * (X i * Y i - X i - Y i))) l (𝓝 (0 : K)) := by
    have h := hnum.div hden hne
    rw [zero_div] at h
    exact h
  have heq : (fun i => (X i - 1) * (Y i - 1) /
        (X i * Y i * (X i * Y i - X i - Y i))) =ᶠ[l] z := by
    filter_upwards [hden.eventually_ne hne, hF] with i hi hFi
    symm
    apply (eq_div_iff hi).2
    unfold baxterF at hFi
    linear_combination hFi
  exact hquot.congr' heq

end Paper.BaxterSurface
