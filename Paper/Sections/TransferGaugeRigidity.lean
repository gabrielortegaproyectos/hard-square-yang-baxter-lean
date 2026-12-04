import Paper.Sections.TransferSliceRigidity
import Paper.Sections.HeightModel

namespace Paper.Transfer

open Paper.FaceEquation Filter
open scoped Topology

/-- Parity of the top-left corner of the face in column i. -/
def stripType {n : ℕ} (t : Bit) (i : Fin (n+1)) : Bit :=
  t + ⟨i.val%2,Nat.mod_lt _ (by decide)⟩

theorem stripType6_flip : ∀ (t : Bit) (i : Fin 6),
    stripType t (i+1) = 1-stripType t i := by decide

theorem stripType8_flip : ∀ (t : Bit) (i : Fin 8),
    stripType t (i+1) = 1-stripType t i := by decide

/-- An arbitrary two-type scalar and horizontal coboundary transformation.
The factors attached to each site cancel across its two neighbouring faces. -/
noncomputable def staggeredGauge (s B C : Bit → ℂ) (W : Types ℂ) : Types ℂ :=
  fun t j => (s t * W t j) *
    pureFace (B (1-t))⁻¹ (B t) (C t) (C (1-t))⁻¹ j

theorem staggeredGauge_local (s B C : Bit → ℂ) (W : Types ℂ)
    (t a b c d : Bit) :
    binary (staggeredGauge s B C W t) a b c d =
      (s t * binary (W t) a b c d) *
      ((B (1-t))⁻¹ ^ a.val * (B t)^b.val * (C t)^c.val * (C (1-t))⁻¹ ^ d.val) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [staggeredGauge,binary,faceIndex,pureFace]

private theorem flip_twice (t : Bit) : 1-(1-t)=t := by
  fin_cases t <;> decide

set_option maxHeartbeats 5000000 in
/-- Cancellation is exact even when some original face weights are zero. -/
theorem staggeredGauge_entry {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (s B C : Bit → ℂ) (hB : ∀ t, B t ≠ 0) (hC : ∀ t, C t ≠ 0)
    (W : Types ℂ) (x y : Row n × Bit) :
    staggeredTransfer (staggeredGauge s B C W) x y =
      (∏ i : Fin (n+1), s (stripType y.2 i)) * staggeredTransfer W x y := by
  classical
  by_cases hp : x.2=1-y.2
  · simp only [staggeredTransfer,if_pos hp]
    change (∏ i : Fin (n+1), binary (staggeredGauge s B C W (stripType y.2 i))
       (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))) = _
    simp_rw [staggeredGauge_local,Finset.prod_mul_distrib]
    have hshift (F : Fin (n+1) → ℂ) :
        (∏ i : Fin (n+1), F (i+1)) = ∏ i : Fin (n+1), F i :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin (n+1))) F
    have htop : (∏ i : Fin (n+1), B (stripType y.2 i) ^ (y.1.val (i+1)).val) =
        (∏ i : Fin (n+1), B (1-stripType y.2 i) ^ (y.1.val i).val) := by
      calc
        _ = ∏ i : Fin (n+1), B (1-stripType y.2 (i+1)) ^ (y.1.val (i+1)).val := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hflip,flip_twice]
        _ = _ := hshift (fun i => B (1-stripType y.2 i) ^ (y.1.val i).val)
    have hbottom : (∏ i : Fin (n+1), (C (1-stripType y.2 i))⁻¹ ^ (x.1.val (i+1)).val) =
        (∏ i : Fin (n+1), (C (stripType y.2 i))⁻¹ ^ (x.1.val i).val) := by
      calc
        _ = ∏ i : Fin (n+1), (C (stripType y.2 (i+1)))⁻¹ ^ (x.1.val (i+1)).val := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hflip]
        _ = _ := hshift (fun i => (C (stripType y.2 i))⁻¹ ^ (x.1.val i).val)
    rw [htop,hbottom]
    have ht : (∏ i : Fin (n+1), (B (1-stripType y.2 i))⁻¹ ^ (y.1.val i).val) *
        (∏ i : Fin (n+1), B (1-stripType y.2 i) ^ (y.1.val i).val) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rw [← mul_pow,inv_mul_cancel₀ (hB _),one_pow]
    have hb : (∏ i : Fin (n+1), C (stripType y.2 i) ^ (x.1.val i).val) *
        (∏ i : Fin (n+1), (C (stripType y.2 i))⁻¹ ^ (x.1.val i).val) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rw [← mul_pow,mul_inv_cancel₀ (hC _),one_pow]
    rw [ht,one_mul,hb,mul_one]
    rfl
  · simp [staggeredTransfer,hp]

theorem stripScale6 (s : Bit → ℂ) (t : Bit) :
    (∏ i : Fin 6, s (stripType t i)) = (s 0*s 1)^3 := by
  fin_cases t <;> simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  · change s 0*(s 1*(s 0*(s 1*(s 0*(s 1*1))))) = _
    ring
  · change s 1*(s 0*(s 1*(s 0*(s 1*(s 0*1))))) = _
    ring

theorem stripScale8 (s : Bit → ℂ) (t : Bit) :
    (∏ i : Fin 8, s (stripType t i)) = (s 0*s 1)^4 := by
  fin_cases t <;> simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  · change s 0*(s 1*(s 0*(s 1*(s 0*(s 1*(s 0*(s 1*1))))))) = _
    ring
  · change s 1*(s 0*(s 1*(s 0*(s 1*(s 0*(s 1*(s 0*1))))))) = _
    ring

noncomputable def gaugeScale (n : ℕ) (W : Types ℂ) : ℂ :=
  ((W 0 0)⁻¹*(W 1 0)⁻¹)^((n+1)/2)

theorem gaugeScale_ne (n : ℕ) (W : Types ℂ) (h0 : ∀ t, W t 0 ≠ 0) :
    gaugeScale n W ≠ 0 := pow_ne_zero _ (mul_ne_zero (inv_ne_zero (h0 0)) (inv_ne_zero (h0 1)))

theorem gaugeSlice_as_gauge (W : Types ℂ)
    (h0 : ∀ t, W t 0 ≠ 0) (h2 : ∀ t, W t 2 ≠ 0) (h3 : ∀ t, W t 3 ≠ 0) :
    gaugeSlice W =
      staggeredGauge (fun t => (W t 0)⁻¹) (fun t => W t 0 / W t 3)
        (fun t => W t 0 / W t 2) W := by
  funext t j
  have ha : (W (1-t) 0 / W (1-t) 3)⁻¹ = W (1-t) 3 / W (1-t) 0 := by
    field_simp [h0 (1-t),h3 (1-t)]
  have hd : (W (1-t) 0 / W (1-t) 2)⁻¹ = W (1-t) 2 / W (1-t) 0 := by
    field_simp [h0 (1-t),h2 (1-t)]
  fin_cases j
  · change W t 0 / W t 0 * (1) = ((W t 0)⁻¹ * W t 0) * (1)
    ring
  · change W t 1 / W t 0 * (W (1-t) 2 / W (1-t) 0) = ((W t 0)⁻¹ * W t 1) * ((W (1-t) 0 / W (1-t) 2)⁻¹)
    rw [hd]
    ring
  · change W t 2 / W t 0 * (W t 0 / W t 2) = ((W t 0)⁻¹ * W t 2) * (W t 0 / W t 2)
    ring
  · change W t 3 / W t 0 * (W t 0 / W t 3) = ((W t 0)⁻¹ * W t 3) * (W t 0 / W t 3)
    ring
  · change W t 4 / W t 0 * ((W t 0 / W t 3)*(W t 0 / W t 2)) = ((W t 0)⁻¹ * W t 4) * ((W t 0 / W t 3)*(W t 0 / W t 2))
    ring
  · change W t 5 / W t 0 * (W (1-t) 3 / W (1-t) 0) = ((W t 0)⁻¹ * W t 5) * ((W (1-t) 0 / W (1-t) 3)⁻¹)
    rw [ha]
    ring
  · change W t 6 / W t 0 * ((W (1-t) 3 / W (1-t) 0)*(W (1-t) 2 / W (1-t) 0)) = ((W t 0)⁻¹ * W t 6) * ((W (1-t) 0 / W (1-t) 3)⁻¹*(W (1-t) 0 / W (1-t) 2)⁻¹)
    rw [ha,hd]
    ring

theorem gaugeSlice_transfer6 (W : Types ℂ)
    (h0 : ∀ t, W t 0 ≠ 0) (h2 : ∀ t, W t 2 ≠ 0) (h3 : ∀ t, W t 3 ≠ 0) :
    staggeredTransfer (n:=5) (gaugeSlice W) = gaugeScale 5 W • staggeredTransfer W := by
  classical
  rw [gaugeSlice_as_gauge W h0 h2 h3]
  ext x y
  rw [staggeredGauge_entry stripType6_flip _ _ _
      (fun t => div_ne_zero (h0 t) (h3 t)) (fun t => div_ne_zero (h0 t) (h2 t)),
    stripScale6 (fun t => (W t 0)⁻¹) y.2]
  rfl

theorem gaugeSlice_transfer8 (W : Types ℂ)
    (h0 : ∀ t, W t 0 ≠ 0) (h2 : ∀ t, W t 2 ≠ 0) (h3 : ∀ t, W t 3 ≠ 0) :
    staggeredTransfer (n:=7) (gaugeSlice W) = gaugeScale 7 W • staggeredTransfer W := by
  classical
  rw [gaugeSlice_as_gauge W h0 h2 h3]
  ext x y
  rw [staggeredGauge_entry stripType8_flip _ _ _
      (fun t => div_ne_zero (h0 t) (h3 t)) (fun t => div_ne_zero (h0 t) (h2 t)),
    stripScale8 (fun t => (W t 0)⁻¹) y.2]
  rfl

def canonicalA4 (z : ℂ) : Types ℂ := fun _ => pureFace z 1 1 1

noncomputable def a4Coordinates (z : ℂ) (W : Types ℂ) : Fin 8 → ℂ :=
  ![W 0 1-1,W 0 4-1,W 0 5/z-1,W 0 6/z-1,
    W 1 1-1,W 1 4-1,W 1 5/z-1,W 1 6/z-1]

theorem a4Coordinates_origin (z : ℂ) (hz : z ≠ 0) :
    a4Coordinates z (canonicalA4 z) = 0 := by
  funext j
  fin_cases j <;> simp [a4Coordinates,canonicalA4,pureFace,hz]

theorem a4Coordinates_reconstruct (z : ℂ) (hz : z ≠ 0) (W : Types ℂ)
    (h : ∀ t, W t 0=1 ∧ W t 2=1 ∧ W t 3=1) :
    a4SliceWeights z (a4Coordinates z W) = W := by
  funext t j
  have h0 := h 0
  have h1 := h 1
  fin_cases t <;> fin_cases j <;>
    simp [a4SliceWeights,logPerturb,a4Transverse,a4Coordinates,pureFace,h0.1,h0.2.1,h0.2.2,
      h1.1,h1.2.1,h1.2.2] <;> field_simp [hz]

theorem gaugeSlice_canonical (z : ℂ) : gaugeSlice (canonicalA4 z) = canonicalA4 z := by
  funext t j
  fin_cases j <;> simp [gaugeSlice,canonicalA4,pureFace]

theorem gaugeSlice_continuous (W : Types ℂ)
    (h0 : ∀ t, W t 0 ≠ 0) (h2 : ∀ t, W t 2 ≠ 0) (h3 : ∀ t, W t 3 ≠ 0) :
    ContinuousAt gaugeSlice W := by
  apply continuousAt_pi.mpr
  intro t
  apply continuousAt_pi.mpr
  intro j
  have he (u : Bit) (k : Fin 7) : ContinuousAt (fun V : Types ℂ => V u k) W := ((continuous_apply k).comp (continuous_apply u)).continuousAt
  have ha := (he (1-t) 3).div (he (1-t) 0) (h0 (1-t))
  have hb := (he t 0).div (he t 3) (h3 t)
  have hc := (he t 0).div (he t 2) (h2 t)
  have hd := (he (1-t) 2).div (he (1-t) 0) (h0 (1-t))
  have hw := (he t j).div (he t 0) (h0 t)
  have hf : ContinuousAt (fun V : Types ℂ => (![1,
      V (1-t) 2 / V (1-t) 0,V t 0 / V t 2,V t 0 / V t 3,
      (V t 0 / V t 3)*(V t 0 / V t 2),V (1-t) 3 / V (1-t) 0,
      (V (1-t) 3 / V (1-t) 0)*(V (1-t) 2 / V (1-t) 0)] : Fin 7 → ℂ) j) W := by
    fin_cases j
    · exact continuousAt_const
    · exact hd
    · exact hc
    · exact hb
    · exact hb.mul hc
    · exact ha
    · exact ha.mul hd
  exact hw.mul hf

theorem a4Coordinates_continuous (z : ℂ) : Continuous (a4Coordinates z) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [a4Coordinates] <;> fun_prop

/-- A scalar gauge preserves the commutation equation and yields a true
proportional transfer matrix once the normalized slice is locally unique. -/
theorem a4LocalOrbit_of_slice (n : ℕ) (z : ℂ) (hz : z ≠ 0)
    (hslice : ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual n z v = 0 → v = 0)
    (hscale : ∀ W : Types ℂ, (∀ t, W t 0 ≠ 0) → (∀ t, W t 2 ≠ 0) →
      (∀ t, W t 3 ≠ 0) →
      staggeredTransfer (n:=n) (gaugeSlice W) = gaugeScale n W • staggeredTransfer W) :
    ∀ᶠ W in 𝓝 (canonicalA4 z), (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer W =
        staggeredTransfer W * staggeredTransfer (canonicalA4 z)) →
      ∃ k : ℂ, staggeredTransfer (n:=n) W = k • staggeredTransfer (canonicalA4 z) := by
  classical
  have h0 (t : Bit) : canonicalA4 z t 0 ≠ 0 := by simp [canonicalA4,pureFace]
  have h2 (t : Bit) : canonicalA4 z t 2 ≠ 0 := by simp [canonicalA4,pureFace]
  have h3 (t : Bit) : canonicalA4 z t 3 ≠ 0 := by simp [canonicalA4,pureFace]
  have he (t : Bit) (j : Fin 7) : ContinuousAt (fun W : Types ℂ => W t j) (canonicalA4 z) := ((continuous_apply j).comp (continuous_apply t)).continuousAt
  have hne (j : Fin 7) (h : ∀ t, canonicalA4 z t j ≠ 0) :
      ∀ᶠ W in 𝓝 (canonicalA4 z), ∀ t, W t j ≠ 0 := by
    have hA := (he 0 j).eventually_ne (h 0)
    have hB := (he 1 j).eventually_ne (h 1)
    filter_upwards [hA,hB] with W ha hb t
    fin_cases t <;> assumption
  have hc := (a4Coordinates_continuous z).continuousAt.comp
    (gaugeSlice_continuous (canonicalA4 z) h0 h2 h3)
  have hcz : a4Coordinates z (gaugeSlice (canonicalA4 z)) = 0 := by
    rw [gaugeSlice_canonical,a4Coordinates_origin z hz]
  have hlocal : ∀ᶠ W in 𝓝 (canonicalA4 z),
      a4SliceResidual n z (a4Coordinates z (gaugeSlice W)) = 0 →
      a4Coordinates z (gaugeSlice W) = 0 := hc.eventually (by
    change ∀ᶠ v in 𝓝 (a4Coordinates z (gaugeSlice (canonicalA4 z))),
      a4SliceResidual n z v = 0 → v = 0
    rw [hcz]
    exact hslice)
  filter_upwards [hne 0 h0,hne 2 h2,hne 3 h3,hlocal] with W hw0 hw2 hw3 hwloc hcomm
  have hsc := hscale W hw0 hw2 hw3
  have hrec := a4Coordinates_reconstruct z hz (gaugeSlice W)
    (gaugeSlice_fixed W hw0 hw2 hw3)
  have hres : a4SliceResidual n z (a4Coordinates z (gaugeSlice W)) = 0 := by
    funext p
    simp only [a4SliceResidual,hrec,hsc,Matrix.smul_mul,Matrix.mul_smul]
    change ((gaugeScale n W • (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer W) -
      gaugeScale n W • (staggeredTransfer W * staggeredTransfer (canonicalA4 z))) : Matrix (Row n × Bit) (Row n × Bit) ℂ) p.1 p.2 = 0
    rw [hcomm,sub_self]
    rfl
  have hzcoord := hwloc hres
  rw [hzcoord,a4Slice_origin] at hrec
  change canonicalA4 z = gaugeSlice W at hrec
  rw [← hrec] at hsc
  refine ⟨(gaugeScale n W)⁻¹,?_⟩
  calc
    staggeredTransfer (n:=n) W = (gaugeScale n W)⁻¹ • (gaugeScale n W • staggeredTransfer W) := by
      rw [smul_smul,inv_mul_cancel₀ (gaugeScale_ne n W hw0),one_smul]
    _ = _ := by rw [← hsc]

theorem a4LocalOrbit6 (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ W in 𝓝 (canonicalA4 z), (staggeredTransfer (n:=5) (canonicalA4 z) * staggeredTransfer W =
        staggeredTransfer W * staggeredTransfer (canonicalA4 z)) →
      ∃ k : ℂ, staggeredTransfer (n:=5) W = k • staggeredTransfer (canonicalA4 z) :=
  a4LocalOrbit_of_slice 5 z hz (a4Slice_local_6 z hz) gaugeSlice_transfer6

theorem a4LocalOrbit8_2_1 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((2 : ℂ)/1)), (staggeredTransfer (n:=7) (canonicalA4 ((2 : ℂ)/1)) * staggeredTransfer W =
        staggeredTransfer W * staggeredTransfer (canonicalA4 ((2 : ℂ)/1))) →
      ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer (canonicalA4 ((2 : ℂ)/1)) :=
  a4LocalOrbit_of_slice 7 ((2 : ℂ)/1) (by norm_num) a4Slice_local_8_2_1 gaugeSlice_transfer8

theorem a4LocalOrbit8_neg1_1 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((-1 : ℂ)/1)), (staggeredTransfer (n:=7) (canonicalA4 ((-1 : ℂ)/1)) * staggeredTransfer W =
        staggeredTransfer W * staggeredTransfer (canonicalA4 ((-1 : ℂ)/1))) →
      ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer (canonicalA4 ((-1 : ℂ)/1)) :=
  a4LocalOrbit_of_slice 7 ((-1 : ℂ)/1) (by norm_num) a4Slice_local_8_neg1_1 gaugeSlice_transfer8

theorem a4LocalOrbit8_1_3 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((1 : ℂ)/3)), (staggeredTransfer (n:=7) (canonicalA4 ((1 : ℂ)/3)) * staggeredTransfer W =
        staggeredTransfer W * staggeredTransfer (canonicalA4 ((1 : ℂ)/3))) →
      ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer (canonicalA4 ((1 : ℂ)/3)) :=
  a4LocalOrbit_of_slice 7 ((1 : ℂ)/3) (by norm_num) a4Slice_local_8_1_3 gaugeSlice_transfer8

theorem a4LocalOrbit8_neg1_4 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((-1 : ℂ)/4)), (staggeredTransfer (n:=7) (canonicalA4 ((-1 : ℂ)/4)) * staggeredTransfer W =
        staggeredTransfer W * staggeredTransfer (canonicalA4 ((-1 : ℂ)/4))) →
      ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer (canonicalA4 ((-1 : ℂ)/4)) :=
  a4LocalOrbit_of_slice 7 ((-1 : ℂ)/4) (by norm_num) a4Slice_local_8_neg1_4 gaugeSlice_transfer8

theorem a4LocalOrbit8_7_5 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((7 : ℂ)/5)), (staggeredTransfer (n:=7) (canonicalA4 ((7 : ℂ)/5)) * staggeredTransfer W =
        staggeredTransfer W * staggeredTransfer (canonicalA4 ((7 : ℂ)/5))) →
      ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer (canonicalA4 ((7 : ℂ)/5)) :=
  a4LocalOrbit_of_slice 7 ((7 : ℂ)/5) (by norm_num) a4Slice_local_8_7_5 gaugeSlice_transfer8

end Paper.Transfer
