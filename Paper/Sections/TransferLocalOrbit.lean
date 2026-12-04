import Paper.Sections.TransferRank6
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace Paper.Transfer

open Filter
open scoped Topology
open Paper.FaceEquation

/-- An invertible derivative on a transverse slice makes its zero fibre
locally a singleton. This is the analytic step after a square minor is
identified with the derivative, not an assumption of local rigidity. -/
theorem transverse_locally_unique {f : (Fin 8 → ℂ) → (Fin 8 → ℂ)}
    {q : Fin 8 → ℂ} {L : (Fin 8 → ℂ) ≃L[ℂ] (Fin 8 → ℂ)}
    (hf : HasStrictFDerivAt f (L : (Fin 8 → ℂ) →L[ℂ] (Fin 8 → ℂ)) q) :
    ∀ᶠ w in 𝓝 q, f w = f q → w = q := by
  filter_upwards [hf.eventually_left_inverse] with w hw h
  rw [h, hf.localInverse_apply_image] at hw
  exact hw.symm

/-- Transport local uniqueness from the transverse coordinates through a
continuous gauge normalization. The functions normal and orbit are the
normalization and the statement that the transfer matrix is proportional.
Here they are arbitrary functions; this lemma says nothing yet about the
staggered transfer. -/
theorem local_orbit_from_slice {V : Type*} [TopologicalSpace V]
    {q : V} {normal : V → (Fin 8 → ℂ)} {f : (Fin 8 → ℂ) → (Fin 8 → ℂ)}
    {L : (Fin 8 → ℂ) ≃L[ℂ] (Fin 8 → ℂ)}
    (hc : ContinuousAt normal q)
    (hf : HasStrictFDerivAt f (L : (Fin 8 → ℂ) →L[ℂ] (Fin 8 → ℂ)) (normal q))
    (solution orbit : V → Prop)
    (hs : ∀ w, solution w → f (normal w) = f (normal q))
    (ho : ∀ w, normal w = normal q → orbit w) :
    ∀ᶠ w in 𝓝 q, solution w → orbit w := by
  have he := hc.eventually (transverse_locally_unique hf)
  filter_upwards [he] with w hw h
  exact ho w (hw (hs w h))

/-- The six gauges fix coordinates 0,2,3 in each type on the open chart.
We use independent type scales rather than choosing a complex square root. -/
noncomputable def gaugeSlice (W : Types ℂ) : Types ℂ :=
  fun t i =>
    let s := W t 0
    let a := W (1-t) 3 / W (1-t) 0
    let b := W t 0 / W t 3
    let c := W t 0 / W t 2
    let d := W (1-t) 2 / W (1-t) 0
    (W t i / s) * (![1,d,c,b,b*c,a,a*d] : Fin 7 → ℂ) i

theorem gaugeSlice_fixed (W : Types ℂ)
    (h0 : ∀ t, W t 0 ≠ 0) (h2 : ∀ t, W t 2 ≠ 0)
    (h3 : ∀ t, W t 3 ≠ 0) (t : Bit) :
    gaugeSlice W t 0 = 1 ∧ gaugeSlice W t 2 = 1 ∧ gaugeSlice W t 3 = 1 := by
  constructor
  · simp [gaugeSlice, h0 t]
  constructor
  · change W t 2 / W t 0 * (W t 0 / W t 2) = 1
    field_simp [h0 t, h2 t]
  · change W t 3 / W t 0 * (W t 0 / W t 3) = 1
    field_simp [h0 t, h3 t]

end Paper.Transfer
