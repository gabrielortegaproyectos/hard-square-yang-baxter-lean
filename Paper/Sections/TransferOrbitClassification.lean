import Paper.Sections.TransferAnalyticContinuation

namespace Paper.Transfer

open Paper.FaceEquation Filter
open scoped Topology

/-! The local solution set consists of gauge-related face weights, not just
face weights whose transfer matrices happen to be proportional. -/

def A4GaugeOrbit (Q W : Types ℂ) : Prop :=
  ∃ s B C : Bit → ℂ, (∀ t, s t ≠ 0) ∧ (∀ t, B t ≠ 0) ∧
    (∀ t, C t ≠ 0) ∧ W = staggeredGauge s B C Q

theorem gaugeSlice_recover (W : Types ℂ)
    (h0 : ∀ t, W t 0 ≠ 0) (h2 : ∀ t, W t 2 ≠ 0)
    (h3 : ∀ t, W t 3 ≠ 0) :
    W = staggeredGauge (fun t => W t 0) (fun t => W t 3 / W t 0)
      (fun t => W t 2 / W t 0) (gaugeSlice W) := by
  funext t j
  fin_cases j <;>
    simp [staggeredGauge,gaugeSlice,pureFace] <;>
    field_simp [h0 t,h0 (1-t),h2 t,h2 (1-t),h3 t,h3 (1-t)]

theorem gaugeOrbit_of_slice (Q W : Types ℂ)
    (h0 : ∀ t, W t 0 ≠ 0) (h2 : ∀ t, W t 2 ≠ 0)
    (h3 : ∀ t, W t 3 ≠ 0) (h : gaugeSlice W = Q) : A4GaugeOrbit Q W := by
  refine ⟨(fun t => W t 0),(fun t => W t 3 / W t 0),
    (fun t => W t 2 / W t 0),h0,
    (fun t => div_ne_zero (h3 t) (h0 t)),
    (fun t => div_ne_zero (h2 t) (h0 t)),?_⟩
  simpa only [h] using gaugeSlice_recover W h0 h2 h3

theorem a4GaugeOrbit_commutes {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (hscale : ∀ (s : Bit → ℂ) (t : Bit),
      (∏ i : Fin (n+1), s (stripType t i)) = (s 0*s 1)^((n+1)/2))
    (Q W : Types ℂ) (h : A4GaugeOrbit Q W) :
    staggeredTransfer (n:=n) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q := by
  classical
  obtain ⟨s,B,C,_,hB,hC,rfl⟩ := h
  have he : staggeredTransfer (n:=n) (staggeredGauge s B C Q) =
      (s 0*s 1)^((n+1)/2) • staggeredTransfer Q := by
    ext x y
    rw [staggeredGauge_entry hflip s B C hB hC,hscale]
    rfl
  rw [he,Matrix.mul_smul,Matrix.smul_mul]

/-- Export the normalized face equality used by the local-rigidity proof. -/
theorem a4GaugeSlice_local_of_slice (n : ℕ) (z : ℂ) (hz : z ≠ 0)
    (hslice : ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual n z v = 0 → v = 0)
    (hscale : ∀ W : Types ℂ, (∀ t, W t 0 ≠ 0) → (∀ t, W t 2 ≠ 0) →
      (∀ t, W t 3 ≠ 0) →
      staggeredTransfer (n:=n) (gaugeSlice W) = gaugeScale n W • staggeredTransfer W) :
    ∀ᶠ W in 𝓝 (canonicalA4 z),
      (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 z)) →
        gaugeSlice W = canonicalA4 z ∧ A4GaugeOrbit (canonicalA4 z) W := by
  classical
  have h0 (t : Bit) : canonicalA4 z t 0 ≠ 0 := by simp [canonicalA4,pureFace]
  have h2 (t : Bit) : canonicalA4 z t 2 ≠ 0 := by simp [canonicalA4,pureFace]
  have h3 (t : Bit) : canonicalA4 z t 3 ≠ 0 := by simp [canonicalA4,pureFace]
  have he (t : Bit) (j : Fin 7) : ContinuousAt (fun W : Types ℂ => W t j) (canonicalA4 z) :=
    ((continuous_apply j).comp (continuous_apply t)).continuousAt
  have hne (j : Fin 7) (h : ∀ t, canonicalA4 z t j ≠ 0) :
      ∀ᶠ W in 𝓝 (canonicalA4 z), ∀ t, W t j ≠ 0 := by
    filter_upwards [(he 0 j).eventually_ne (h 0),(he 1 j).eventually_ne (h 1)] with W ha hb t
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
      gaugeScale n W • (staggeredTransfer W * staggeredTransfer (canonicalA4 z))) :
        Matrix (Row n × Bit) (Row n × Bit) ℂ) p.1 p.2 = 0
    rw [hcomm,sub_self]
    rfl
  have hzcoord := hwloc hres
  rw [hzcoord,a4Slice_origin] at hrec
  have hnorm : gaugeSlice W = canonicalA4 z := hrec.symm
  exact ⟨hnorm,gaugeOrbit_of_slice _ W hw0 hw2 hw3 hnorm⟩

theorem a4GaugeOrbit_local_of_slice (n : ℕ) (z : ℂ) (hz : z ≠ 0)
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (hscale : ∀ (s : Bit → ℂ) (t : Bit),
      (∏ i : Fin (n+1), s (stripType t i)) = (s 0*s 1)^((n+1)/2))
    (hslice : ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual n z v = 0 → v = 0)
    (hnorm : ∀ W : Types ℂ, (∀ t, W t 0 ≠ 0) → (∀ t, W t 2 ≠ 0) →
      (∀ t, W t 3 ≠ 0) →
      staggeredTransfer (n:=n) (gaugeSlice W) = gaugeScale n W • staggeredTransfer W) :
    ∀ᶠ W in 𝓝 (canonicalA4 z),
      (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 z)) ↔
        A4GaugeOrbit (canonicalA4 z) W := by
  filter_upwards [a4GaugeSlice_local_of_slice n z hz hslice hnorm] with W hW
  exact ⟨fun h => (hW h).2,a4GaugeOrbit_commutes hflip hscale _ W⟩

theorem a4GaugeOrbit_local6 (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ W in 𝓝 (canonicalA4 z),
      (staggeredTransfer (n:=5) (canonicalA4 z) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 z)) ↔
        A4GaugeOrbit (canonicalA4 z) W :=
  a4GaugeOrbit_local_of_slice 5 z hz stripType6_flip stripScale6
    (a4Slice_local_6 z hz) gaugeSlice_transfer6

theorem a4GaugeOrbit_local8_2_1 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((2 : ℂ)/1)),
      (staggeredTransfer (n:=7) (canonicalA4 ((2 : ℂ)/1)) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 ((2 : ℂ)/1))) ↔
        A4GaugeOrbit (canonicalA4 ((2 : ℂ)/1)) W :=
  a4GaugeOrbit_local_of_slice 7 ((2 : ℂ)/1) (by norm_num) stripType8_flip stripScale8
    a4Slice_local_8_2_1 gaugeSlice_transfer8

theorem a4GaugeOrbit_local8_neg1_1 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((-1 : ℂ)/1)),
      (staggeredTransfer (n:=7) (canonicalA4 ((-1 : ℂ)/1)) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 ((-1 : ℂ)/1))) ↔
        A4GaugeOrbit (canonicalA4 ((-1 : ℂ)/1)) W :=
  a4GaugeOrbit_local_of_slice 7 ((-1 : ℂ)/1) (by norm_num) stripType8_flip stripScale8
    a4Slice_local_8_neg1_1 gaugeSlice_transfer8

theorem a4GaugeOrbit_local8_1_3 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((1 : ℂ)/3)),
      (staggeredTransfer (n:=7) (canonicalA4 ((1 : ℂ)/3)) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 ((1 : ℂ)/3))) ↔
        A4GaugeOrbit (canonicalA4 ((1 : ℂ)/3)) W :=
  a4GaugeOrbit_local_of_slice 7 ((1 : ℂ)/3) (by norm_num) stripType8_flip stripScale8
    a4Slice_local_8_1_3 gaugeSlice_transfer8

theorem a4GaugeOrbit_local8_neg1_4 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((-1 : ℂ)/4)),
      (staggeredTransfer (n:=7) (canonicalA4 ((-1 : ℂ)/4)) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 ((-1 : ℂ)/4))) ↔
        A4GaugeOrbit (canonicalA4 ((-1 : ℂ)/4)) W :=
  a4GaugeOrbit_local_of_slice 7 ((-1 : ℂ)/4) (by norm_num) stripType8_flip stripScale8
    a4Slice_local_8_neg1_4 gaugeSlice_transfer8

theorem a4GaugeOrbit_local8_7_5 :
    ∀ᶠ W in 𝓝 (canonicalA4 ((7 : ℂ)/5)),
      (staggeredTransfer (n:=7) (canonicalA4 ((7 : ℂ)/5)) * staggeredTransfer W =
       staggeredTransfer W * staggeredTransfer (canonicalA4 ((7 : ℂ)/5))) ↔
        A4GaugeOrbit (canonicalA4 ((7 : ℂ)/5)) W :=
  a4GaugeOrbit_local_of_slice 7 ((7 : ℂ)/5) (by norm_num) stripType8_flip stripScale8
    a4Slice_local_8_7_5 gaugeSlice_transfer8

/-! Logarithmic tangent coordinates are nonsingular at every pure face.
The following explicit kernel description retains all fourteen coordinates. -/

def a4LogGauge (s B C : Bit → ℂ) : Types ℂ :=
  fun t => ![s t,s t-C (1-t),s t+C t,s t+B t,
    s t+B t+C t,s t-B (1-t),s t-B (1-t)-C (1-t)]

private def a4GaugeCharacter (s B C : Bit → ℂ) (t a b c d : Bit) : ℂ :=
  s t + B t * (b.val : ℂ) - B (1-t) * (a.val : ℂ) +
    C t * (c.val : ℂ) - C (1-t) * (d.val : ℂ)

private theorem a4LogGauge_local (s B C : Bit → ℂ) (t a b c d : Bit)
    (h : (faceIndex a b c d).isSome = true) :
    binary (a4LogGauge s B C t) a b c d = a4GaugeCharacter s B C t a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [a4LogGauge,a4GaugeCharacter,binary,faceIndex]

private theorem a4Flip (t : Bit) : 1-(1-t)=t := by
  fin_cases t <;> decide

private theorem a4GaugeCharacter_sum {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (s B C : Bit → ℂ) (x y : Row n × Bit) :
    (∑ i : Fin (n+1), a4GaugeCharacter s B C (stripType y.2 i)
      (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))) =
      ∑ i : Fin (n+1), s (stripType y.2 i) := by
  have hshift (F : Fin (n+1) → ℂ) :
      (∑ i : Fin (n+1), F (i+1)) = ∑ i : Fin (n+1), F i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) F
  have ht : (∑ i : Fin (n+1), B (stripType y.2 i) * ((y.1.val (i+1)).val : ℂ)) =
      ∑ i : Fin (n+1), B (1-stripType y.2 i) * ((y.1.val i).val : ℂ) := by
    calc
      _ = ∑ i : Fin (n+1), B (1-stripType y.2 (i+1)) * ((y.1.val (i+1)).val : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hflip,a4Flip]
      _ = _ := hshift (fun i => B (1-stripType y.2 i) * ((y.1.val i).val : ℂ))
  have hb : (∑ i : Fin (n+1), C (1-stripType y.2 i) * ((x.1.val (i+1)).val : ℂ)) =
      ∑ i : Fin (n+1), C (stripType y.2 i) * ((x.1.val i).val : ℂ) := by
    calc
      _ = ∑ i : Fin (n+1), C (stripType y.2 (i+1)) * ((x.1.val (i+1)).val : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hflip]
      _ = _ := hshift (fun i => C (stripType y.2 i) * ((x.1.val i).val : ℂ))
  simp only [a4GaugeCharacter,Finset.sum_add_distrib,Finset.sum_sub_distrib,ht,hb]
  ring

private theorem a4LogGauge_weighted {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (Q : Types ℂ) (s B C : Bit → ℂ) (x y : Row n × Bit) :
    staggeredTransfer Q x y * staggeredLogCount (a4LogGauge s B C) x y =
      (∑ i : Fin (n+1), s (stripType y.2 i)) * staggeredTransfer Q x y := by
  classical
  by_cases hT : staggeredTransfer Q x y = 0
  · simp [hT]
  have hp : x.2 = 1-y.2 := by
    by_contra hp
    exact hT (by simp [staggeredTransfer,hp])
  have hprod : (∏ i : Fin (n+1), binary (Q (stripType y.2 i))
      (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))) ≠ 0 := by
    simpa [staggeredTransfer,hp,stripType] using hT
  have he (i : Fin (n+1)) :
      binary (a4LogGauge s B C (stripType y.2 i))
        (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1)) =
      a4GaugeCharacter s B C (stripType y.2 i)
        (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1)) := by
    have hne := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    apply a4LogGauge_local
    cases hf : faceIndex (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1)) with
    | none => simp [binary,hf] at hne
    | some j => rfl
  have hc : staggeredLogCount (a4LogGauge s B C) x y =
      ∑ i : Fin (n+1), s (stripType y.2 i) := by
    change (∑ i : Fin (n+1), binary (a4LogGauge s B C (stripType y.2 i))
      (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))) = _
    simp_rw [he]
    exact a4GaugeCharacter_sum hflip s B C x y
  rw [hc,mul_comm]

private theorem a4Scale_sum6 (s : Bit → ℂ) (t : Bit) :
    (∑ i : Fin 6, s (stripType t i)) = 3*(s 0+s 1) := by
  fin_cases t <;> simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change s 0+(s 1+(s 0+(s 1+(s 0+(s 1+0))))) = _
    ring
  · change s 1+(s 0+(s 1+(s 0+(s 1+(s 0+0))))) = _
    ring

private theorem a4Scale_sum8 (s : Bit → ℂ) (t : Bit) :
    (∑ i : Fin 8, s (stripType t i)) = 4*(s 0+s 1) := by
  fin_cases t <;> simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change s 0+(s 1+(s 0+(s 1+(s 0+(s 1+(s 0+(s 1+0))))))) = _
    ring
  · change s 1+(s 0+(s 1+(s 0+(s 1+(s 0+(s 1+(s 0+0))))))) = _
    ring

noncomputable def a4LogResidual {n : ℕ} (z : ℂ) (H : Types ℂ)
    (x y : Row n × Bit) : ℂ :=
  deriv (fun t : ℂ =>
    ((staggeredTransfer (n:=n) (canonicalA4 z) *
       staggeredTransfer (logPerturb (canonicalA4 z) H t) -
      staggeredTransfer (logPerturb (canonicalA4 z) H t) *
       staggeredTransfer (canonicalA4 z)) : Matrix (Row n × Bit) (Row n × Bit) ℂ) x y) 0

theorem a4LogResidual_hasDerivAt {n : ℕ} (z : ℂ) (H : Types ℂ) (x y : Row n × Bit) :
    HasDerivAt (fun t : ℂ =>
      (staggeredTransfer (n:=n) (canonicalA4 z) *
         staggeredTransfer (n:=n) (logPerturb (canonicalA4 z) H t) -
       staggeredTransfer (n:=n) (logPerturb (canonicalA4 z) H t) *
         staggeredTransfer (n:=n) (canonicalA4 z)) x y) (a4LogResidual z H x y) 0 := by
  have h := staggered_log_commutator_derivative (canonicalA4 z) H x y
  have he : a4LogResidual z H x y =
      ∑ j : Row n × Bit,
        staggeredTransfer (canonicalA4 z) x j * staggeredTransfer (canonicalA4 z) j y *
          (staggeredLogCount H j y - staggeredLogCount H x j) := h.deriv
  rw [he]
  exact h

theorem a4LogResidual_actual {n : ℕ} (z : ℂ) (H : Types ℂ) (x y : Row n × Bit) :
    a4LogResidual z H x y =
      ∑ j : Row n × Bit,
        staggeredTransfer (canonicalA4 z) x j * staggeredTransfer (canonicalA4 z) j y *
          (staggeredLogCount H j y - staggeredLogCount H x j) :=
  (staggered_log_commutator_derivative (canonicalA4 z) H x y).deriv

private theorem a4Binary_add (H J : Types ℂ) (t a b c d : Bit) :
    binary ((fun p j => H p j + J p j) t) a b c d =
      binary (H t) a b c d + binary (J t) a b c d := by
  cases h : faceIndex a b c d <;> simp [binary,h]

private theorem a4LogCount_add {n : ℕ} (H J : Types ℂ) (x y : Row n × Bit) :
    staggeredLogCount (fun p j => H p j + J p j) x y =
      staggeredLogCount H x y + staggeredLogCount J x y := by
  simp only [staggeredLogCount,a4Binary_add,Finset.sum_add_distrib]

theorem a4LogResidual_add {n : ℕ} (z : ℂ) (H J : Types ℂ) (x y : Row n × Bit) :
    a4LogResidual z (fun p j => H p j + J p j) x y =
      a4LogResidual z H x y + a4LogResidual z J x y := by
  classical
  simp only [a4LogResidual_actual,a4LogCount_add]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem a4LogResidual_gauge_zero {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (z : ℂ) (s B C : Bit → ℂ) (v : ℂ)
    (hs : ∀ t : Bit, (∑ i : Fin (n+1), s (stripType t i)) = v)
    (x y : Row n × Bit) : a4LogResidual z (a4LogGauge s B C) x y = 0 := by
  classical
  rw [a4LogResidual_actual]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = staggeredTransfer (canonicalA4 z) x j *
        (staggeredTransfer (canonicalA4 z) j y * staggeredLogCount (a4LogGauge s B C) j y) -
        (staggeredTransfer (canonicalA4 z) x j * staggeredLogCount (a4LogGauge s B C) x j) *
        staggeredTransfer (canonicalA4 z) j y := by ring
    _ = 0 := by
      rw [a4LogGauge_weighted hflip _ s B C j y,
        a4LogGauge_weighted hflip _ s B C x j,hs y.2,hs j.2]
      ring

def a4LogScale (H : Types ℂ) : Bit → ℂ := fun t => H t 0
def a4LogTop (H : Types ℂ) : Bit → ℂ := fun t => H t 3-H t 0
def a4LogBottom (H : Types ℂ) : Bit → ℂ := fun t => H t 2-H t 0

def a4LogCoordinates (H : Types ℂ) : Fin 8 → ℂ :=
  let G := a4LogGauge (a4LogScale H) (a4LogTop H) (a4LogBottom H)
  ![H 0 1-G 0 1,H 0 4-G 0 4,H 0 5-G 0 5,H 0 6-G 0 6,
    H 1 1-G 1 1,H 1 4-G 1 4,H 1 5-G 1 5,H 1 6-G 1 6]

theorem a4Log_decomposition (H : Types ℂ) :
    H = fun t j => a4LogGauge (a4LogScale H) (a4LogTop H) (a4LogBottom H) t j +
      a4Transverse (a4LogCoordinates H) t j := by
  funext t j
  fin_cases t <;> fin_cases j <;>
    simp [a4LogGauge,a4LogScale,a4LogTop,a4LogBottom,a4LogCoordinates,a4Transverse]

/-- The six parameters are independent: entries 0, 3 and 2 of each type
recover them uniquely. -/
theorem a4LogGauge_injective (s B C s' B' C' : Bit → ℂ)
    (h : a4LogGauge s B C = a4LogGauge s' B' C') :
    s=s' ∧ B=B' ∧ C=C' := by
  have hs : s=s' := by
    funext t
    exact congrFun (congrFun h t) 0
  have hB : B=B' := by
    funext t
    have he : s t+B t=s' t+B' t := congrFun (congrFun h t) 3
    rw [←hs] at he
    exact add_left_cancel he
  have hC : C=C' := by
    funext t
    have he : s t+C t=s' t+C' t := congrFun (congrFun h t) 2
    rw [←hs] at he
    exact add_left_cancel he
  exact ⟨hs,hB,hC⟩

private theorem a4LogResidual_decomp {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (z : ℂ) (H : Types ℂ) (v : ℂ)
    (hs : ∀ t : Bit, (∑ i : Fin (n+1), a4LogScale H (stripType t i)) = v)
    (x y : Row n × Bit) :
    a4LogResidual z H x y = a4LogResidual z (a4Transverse (a4LogCoordinates H)) x y := by
  calc
    _ = a4LogResidual z (fun t j =>
        a4LogGauge (a4LogScale H) (a4LogTop H) (a4LogBottom H) t j +
          a4Transverse (a4LogCoordinates H) t j) x y :=
      congrArg (fun J => a4LogResidual z J x y) (a4Log_decomposition H)
    _ = _ := by
      rw [a4LogResidual_add,a4LogResidual_gauge_zero hflip z _ _ _ v hs,zero_add]

/-- An exact description of the full tangent kernel from the certified
eight-coordinate transverse kernel. -/
theorem a4LogKernel_of_transverse {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (hsum : ∀ s : Bit → ℂ, ∃ v : ℂ,
      ∀ t : Bit, (∑ i : Fin (n+1), s (stripType t i)) = v)
    (z : ℂ)
    (hrank : ∀ xs : Fin 8 → ℂ,
      (∀ x y : Row n × Bit, a4LogResidual z (a4Transverse xs) x y = 0) → xs = 0)
    (H : Types ℂ) :
    (∀ x y : Row n × Bit, a4LogResidual z H x y = 0) ↔
      ∃ s B C : Bit → ℂ, H = a4LogGauge s B C := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := hsum (a4LogScale H)
    have hx : a4LogCoordinates H = 0 := hrank _ (by
      intro x y
      rw [←a4LogResidual_decomp hflip z H v hv]
      exact h x y)
    refine ⟨a4LogScale H,a4LogTop H,a4LogBottom H,?_⟩
    calc
      H = _ := a4Log_decomposition H
      _ = a4LogGauge (a4LogScale H) (a4LogTop H) (a4LogBottom H) := by
        rw [hx]
        funext t j
        fin_cases t <;> fin_cases j <;> simp [a4Transverse]
  · rintro ⟨s,B,C,rfl⟩
    obtain ⟨v,hv⟩ := hsum s
    exact a4LogResidual_gauge_zero hflip z s B C v hv

theorem a4LogKernel6_iff (z : ℂ) (hz : z ≠ 0) (H : Types ℂ) :
    (∀ x y : Row 5 × Bit, a4LogResidual z H x y = 0) ↔
      ∃ s B C : Bit → ℂ, H = a4LogGauge s B C := by
  apply a4LogKernel_of_transverse stripType6_flip
    (fun s => ⟨3*(s 0+s 1),a4Scale_sum6 s⟩) z ?_ H
  intro xs hx
  have hk (i k : Fin 36) : HasDerivAt (fun t => a4Commutator6 z xs t i k) 0 0 := by
    have he := a4LogResidual_hasDerivAt z (a4Transverse xs) (indexedRow6 i) (indexedRow6 k)
    rw [hx] at he
    exact he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank6 z hz xs hk
  funext i
  fin_cases i <;> assumption

theorem a4LogKernel8_2_1_iff (H : Types ℂ) :
    (∀ x y : Row 7 × Bit, a4LogResidual ((2 : ℂ)/1) H x y = 0) ↔
      ∃ s B C : Bit → ℂ, H = a4LogGauge s B C := by
  apply a4LogKernel_of_transverse stripType8_flip
    (fun s => ⟨4*(s 0+s 1),a4Scale_sum8 s⟩) ((2 : ℂ)/1) ?_ H
  intro xs hx
  have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((2 : ℂ)/1) xs t i k) 0 0 := by
    have he := a4LogResidual_hasDerivAt ((2 : ℂ)/1) (a4Transverse xs) (indexedRow8 i) (indexedRow8 k)
    rw [hx] at he
    exact he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_2_1 xs hk
  funext i
  fin_cases i <;> assumption

theorem a4LogKernel8_neg1_1_iff (H : Types ℂ) :
    (∀ x y : Row 7 × Bit, a4LogResidual ((-1 : ℂ)/1) H x y = 0) ↔
      ∃ s B C : Bit → ℂ, H = a4LogGauge s B C := by
  apply a4LogKernel_of_transverse stripType8_flip
    (fun s => ⟨4*(s 0+s 1),a4Scale_sum8 s⟩) ((-1 : ℂ)/1) ?_ H
  intro xs hx
  have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((-1 : ℂ)/1) xs t i k) 0 0 := by
    have he := a4LogResidual_hasDerivAt ((-1 : ℂ)/1) (a4Transverse xs) (indexedRow8 i) (indexedRow8 k)
    rw [hx] at he
    exact he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_neg1_1 xs hk
  funext i
  fin_cases i <;> assumption

theorem a4LogKernel8_1_3_iff (H : Types ℂ) :
    (∀ x y : Row 7 × Bit, a4LogResidual ((1 : ℂ)/3) H x y = 0) ↔
      ∃ s B C : Bit → ℂ, H = a4LogGauge s B C := by
  apply a4LogKernel_of_transverse stripType8_flip
    (fun s => ⟨4*(s 0+s 1),a4Scale_sum8 s⟩) ((1 : ℂ)/3) ?_ H
  intro xs hx
  have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((1 : ℂ)/3) xs t i k) 0 0 := by
    have he := a4LogResidual_hasDerivAt ((1 : ℂ)/3) (a4Transverse xs) (indexedRow8 i) (indexedRow8 k)
    rw [hx] at he
    exact he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_1_3 xs hk
  funext i
  fin_cases i <;> assumption

theorem a4LogKernel8_neg1_4_iff (H : Types ℂ) :
    (∀ x y : Row 7 × Bit, a4LogResidual ((-1 : ℂ)/4) H x y = 0) ↔
      ∃ s B C : Bit → ℂ, H = a4LogGauge s B C := by
  apply a4LogKernel_of_transverse stripType8_flip
    (fun s => ⟨4*(s 0+s 1),a4Scale_sum8 s⟩) ((-1 : ℂ)/4) ?_ H
  intro xs hx
  have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((-1 : ℂ)/4) xs t i k) 0 0 := by
    have he := a4LogResidual_hasDerivAt ((-1 : ℂ)/4) (a4Transverse xs) (indexedRow8 i) (indexedRow8 k)
    rw [hx] at he
    exact he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_neg1_4 xs hk
  funext i
  fin_cases i <;> assumption

theorem a4LogKernel8_7_5_iff (H : Types ℂ) :
    (∀ x y : Row 7 × Bit, a4LogResidual ((7 : ℂ)/5) H x y = 0) ↔
      ∃ s B C : Bit → ℂ, H = a4LogGauge s B C := by
  apply a4LogKernel_of_transverse stripType8_flip
    (fun s => ⟨4*(s 0+s 1),a4Scale_sum8 s⟩) ((7 : ℂ)/5) ?_ H
  intro xs hx
  have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((7 : ℂ)/5) xs t i k) 0 0 := by
    have he := a4LogResidual_hasDerivAt ((7 : ℂ)/5) (a4Transverse xs) (indexedRow8 i) (indexedRow8 k)
    rw [hx] at he
    exact he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_7_5 xs hk
  funext i
  fin_cases i <;> assumption

end Paper.Transfer
