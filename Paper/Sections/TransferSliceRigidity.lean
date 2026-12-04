import Paper.Sections.A4ActualRank8
import Paper.Sections.BinaryActualRank
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.ContinuousInverse

namespace Paper.Transfer

open Paper.FaceEquation Filter
open scoped Topology

/-- A smooth finite-dimensional map with trivial directional kernel has
a locally singleton fibre. The codomain may have more coordinates than
the domain: a continuous linear left inverse reduces to a square map. -/
theorem local_fibre_of_directional_kernel {d : ℕ} {I : Type*} [Fintype I]
    (f : (Fin d → ℂ) → (I → ℂ)) (hf : ContDiff ℂ 1 f)
    (hker : ∀ v : Fin d → ℂ, (∀ i, HasDerivAt (fun t : ℂ => f (t • v) i) 0 0) → v = 0) :
    ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), f v = f 0 → v = 0 := by
  classical
  let D := fderiv ℂ f (0 : Fin d → ℂ)
  have hd : HasStrictFDerivAt f D 0 := hf.hasStrictFDerivAt (by decide)
  have hz (v : Fin d → ℂ) (hv : D v = 0) : v = 0 := by
    apply hker v
    intro i
    let L := ContinuousLinearMap.toSpanSingleton ℂ v
    have hl : HasFDerivAt (fun t : ℂ => t • v) L 0 := L.hasFDerivAt
    have hd' : HasFDerivAt f D ((0 : ℂ) • v) := by simpa using hd.hasFDerivAt
    have hcomp := hd'.comp 0 hl
    let E : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have he : HasFDerivAt (fun w : I → ℂ => w i) E (f ((0 : ℂ) • v)) := E.hasFDerivAt
    have hr := (he.comp 0 hcomp).hasDerivAt
    change HasDerivAt (fun t : ℂ => f (t • v) i) ((D ((1 : ℂ) • v)) i) 0 at hr
    simpa [hv] using hr
  have hi : Function.Injective D := by
    intro u v h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, h, sub_self]
  obtain ⟨G,hG⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hg : HasStrictFDerivAt (fun w : I → ℂ => G w) G (f 0) := G.hasStrictFDerivAt
  have hc := hg.comp (0 : Fin d → ℂ) hd
  have hGD : G.comp D = (ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) :
      (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := by
    ext v i
    exact congrFun (hG v) i
  rw [hGD] at hc
  filter_upwards [hc.eventually_left_inverse] with v hleft hv
  have hq : (fun x => G (f x)) v = (fun x => G (f x)) 0 := congrArg G hv
  change G (f v) = G (f 0) at hq
  rw [hq, hc.localInverse_apply_image] at hleft
  exact hleft.symm

private theorem smooth_finprod {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → (Fin d → ℂ) → ℂ) (h : ∀ i, ContDiff ℂ 1 (g i)) :
    ContDiff ℂ 1 (fun v => ∏ i ∈ s, g i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℂ 1 (fun _ : Fin d → ℂ => (1:ℂ)))
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (h i).mul ih

private theorem smooth_finsum {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → (Fin d → ℂ) → ℂ) (h : ∀ i, ContDiff ℂ 1 (g i)) :
    ContDiff ℂ 1 (fun v => ∑ i ∈ s, g i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℂ 1 (fun _ : Fin d → ℂ => (0:ℂ)))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem smooth_binary_face {d : ℕ} (W : (Fin d → ℂ) → BinaryWeights ℂ)
    (h : ∀ j, ContDiff ℂ 1 (fun v => W v j)) (a b c d' : Bit) :
    ContDiff ℂ 1 (fun v => binary (W v) a b c d') := by
  cases he : faceIndex a b c d' with
  | none =>
    simp only [binary,he]
    change ContDiff ℂ 1 (fun _ : Fin d → ℂ => (0:ℂ))
    exact contDiff_const
  | some j =>
    simp only [binary,he]
    change ContDiff ℂ 1 (fun v => W v j)
    exact h j

theorem smooth_binary_entry {n d : ℕ} (W : (Fin d → ℂ) → BinaryWeights ℂ)
    (h : ∀ j, ContDiff ℂ 1 (fun v => W v j)) (x y : Row n) :
    ContDiff ℂ 1 (fun v => transfer (W v) x y) := by
  unfold transfer
  apply smooth_finprod
  intro i
  exact smooth_binary_face W h _ _ _ _

theorem smooth_staggered_entry {n d : ℕ} (W : (Fin d → ℂ) → Types ℂ)
    (h : ∀ p j, ContDiff ℂ 1 (fun v => W v p j)) (x y : Row n × Bit) :
    ContDiff ℂ 1 (fun v => staggeredTransfer (W v) x y) := by
  by_cases hp : x.2=1-y.2
  · simp only [staggeredTransfer,if_pos hp]
    apply smooth_finprod
    intro i
    exact smooth_binary_face (fun v => W v _) (h _) _ _ _ _
  · simpa only [staggeredTransfer,if_neg hp] using
      (contDiff_const : ContDiff ℂ 1 (fun _ : Fin d → ℂ => (0:ℂ)))

/-- The affine logarithmic chart has origin at the canonical pure face. -/
noncomputable def binarySliceWeights (z : ℂ) (v : Fin 4 → ℂ) : BinaryWeights ℂ :=
  binaryPerturb (pureFace z 1 1 1) (binaryTransverse v) 1

noncomputable def a4SliceWeights (z : ℂ) (v : Fin 8 → ℂ) : Types ℂ :=
  logPerturb (fun _ => pureFace z 1 1 1) (a4Transverse v) 1

theorem binarySlice_line (z t : ℂ) (v : Fin 4 → ℂ) :
    binarySliceWeights z (t • v) = binaryPerturb (pureFace z 1 1 1) (binaryTransverse v) t := by
  funext j
  fin_cases j <;> simp [binarySliceWeights,binaryPerturb,binaryTransverse,Pi.smul_apply]

theorem a4Slice_line (z t : ℂ) (v : Fin 8 → ℂ) :
    a4SliceWeights z (t • v) = logPerturb (fun _ => pureFace z 1 1 1) (a4Transverse v) t := by
  funext p j
  fin_cases p <;> fin_cases j <;>
    simp [a4SliceWeights,logPerturb,a4Transverse,Pi.smul_apply]

theorem binarySlice_origin (z : ℂ) : binarySliceWeights z 0 = pureFace z 1 1 1 := by
  funext j
  fin_cases j <;> simp [binarySliceWeights,binaryPerturb,binaryTransverse]

theorem a4Slice_origin (z : ℂ) : a4SliceWeights z 0 = fun _ => pureFace z 1 1 1 := by
  funext p j
  fin_cases p <;> fin_cases j <;> simp [a4SliceWeights,logPerturb,a4Transverse]

private theorem smooth_binary_slice (z : ℂ) (j : Fin 7) :
    ContDiff ℂ 1 (fun v => binarySliceWeights z v j) := by
  fin_cases j <;> simp [binarySliceWeights,binaryPerturb,binaryTransverse,pureFace]
  all_goals fun_prop

private theorem smooth_a4_slice (z : ℂ) (p : Bit) (j : Fin 7) :
    ContDiff ℂ 1 (fun v => a4SliceWeights z v p j) := by
  fin_cases p <;> fin_cases j <;> simp [a4SliceWeights,logPerturb,a4Transverse,pureFace]
  all_goals fun_prop

noncomputable def binarySliceResidual (n : ℕ) (z : ℂ) (v : Fin 4 → ℂ)
    (p : Row n × Row n) : ℂ := by
  classical
  let Q := pureFace z 1 1 1
  exact (transfer (n:=n) Q * transfer (n:=n) (binarySliceWeights z v) -
    transfer (n:=n) (binarySliceWeights z v) * transfer (n:=n) Q) p.1 p.2

noncomputable def a4SliceResidual (n : ℕ) (z : ℂ) (v : Fin 8 → ℂ)
    (p : (Row n × Bit) × (Row n × Bit)) : ℂ := by
  classical
  let Q : Types ℂ := fun _ => pureFace z 1 1 1
  exact (staggeredTransfer (n:=n) Q * staggeredTransfer (n:=n) (a4SliceWeights z v) -
    staggeredTransfer (n:=n) (a4SliceWeights z v) * staggeredTransfer (n:=n) Q) p.1 p.2

theorem binarySlice_smooth (n : ℕ) (z : ℂ) : ContDiff ℂ 1 (binarySliceResidual n z) := by
  classical
  apply contDiff_pi.mpr
  intro p
  simp only [binarySliceResidual,Matrix.sub_apply,Matrix.mul_apply]
  apply ContDiff.sub
  · apply smooth_finsum
    intro j
    exact contDiff_const.mul (smooth_binary_entry _ (smooth_binary_slice z) j p.2)
  · apply smooth_finsum
    intro j
    exact (smooth_binary_entry _ (smooth_binary_slice z) p.1 j).mul contDiff_const

theorem a4Slice_smooth (n : ℕ) (z : ℂ) : ContDiff ℂ 1 (a4SliceResidual n z) := by
  classical
  apply contDiff_pi.mpr
  intro p
  simp only [a4SliceResidual,Matrix.sub_apply,Matrix.mul_apply]
  apply ContDiff.sub
  · apply smooth_finsum
    intro j
    exact contDiff_const.mul (smooth_staggered_entry _ (smooth_a4_slice z) j p.2)
  · apply smooth_finsum
    intro j
    exact (smooth_staggered_entry _ (smooth_a4_slice z) p.1 j).mul contDiff_const

theorem binarySlice_zero (n : ℕ) (z : ℂ) : binarySliceResidual n z 0 = 0 := by
  classical
  funext p
  simp [binarySliceResidual,binarySlice_origin]

theorem a4Slice_zero (n : ℕ) (z : ℂ) : a4SliceResidual n z 0 = 0 := by
  classical
  funext p
  simp [a4SliceResidual,a4Slice_origin]

/-- Genuine local uniqueness on the four-dimensional normalized chart. -/
theorem binarySlice_local_5 (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : Fin 4 → ℂ), binarySliceResidual 4 z v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (binarySliceResidual 4 z) (binarySlice_smooth 4 z) (by
    intro v hv
    have hk (x y : Row 4) : binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse v) x y = 0 := by
      have he := hv (x,y)
      simp only [binarySliceResidual,binarySlice_line] at he
      exact (binary_log_commutator_derivative (pureFace z 1 1 1) (binaryTransverse v) x y).unique he
    obtain ⟨h0,h1,h2,h3⟩ := binaryActualRank5 z hz v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [binarySlice_zero] using h

/-- Genuine local uniqueness on the four-dimensional normalized chart. -/
theorem binarySlice_local_6 (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : Fin 4 → ℂ), binarySliceResidual 5 z v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (binarySliceResidual 5 z) (binarySlice_smooth 5 z) (by
    intro v hv
    have hk (x y : Row 5) : binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse v) x y = 0 := by
      have he := hv (x,y)
      simp only [binarySliceResidual,binarySlice_line] at he
      exact (binary_log_commutator_derivative (pureFace z 1 1 1) (binaryTransverse v) x y).unique he
    obtain ⟨h0,h1,h2,h3⟩ := binaryActualRank6 z hz v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [binarySlice_zero] using h

/-- Genuine local uniqueness on the four-dimensional normalized chart. -/
theorem binarySlice_local_7 (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : Fin 4 → ℂ), binarySliceResidual 6 z v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (binarySliceResidual 6 z) (binarySlice_smooth 6 z) (by
    intro v hv
    have hk (x y : Row 6) : binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse v) x y = 0 := by
      have he := hv (x,y)
      simp only [binarySliceResidual,binarySlice_line] at he
      exact (binary_log_commutator_derivative (pureFace z 1 1 1) (binaryTransverse v) x y).unique he
    obtain ⟨h0,h1,h2,h3⟩ := binaryActualRank7 z hz v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [binarySlice_zero] using h

theorem a4Slice_local_6 (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual 5 z v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (a4SliceResidual 5 z) (a4Slice_smooth 5 z) (by
    intro v hv
    have hk (i k : Fin 36) : HasDerivAt (fun t => a4Commutator6 z v t i k) 0 0 := by
      have he := hv (indexedRow6 i,indexedRow6 k)
      simpa only [a4SliceResidual,a4Slice_line,a4Commutator6] using he
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank6 z hz v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [a4Slice_zero] using h

theorem a4Slice_local_8_2_1  :
    ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual 7 ((2 : ℂ)/1) v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (a4SliceResidual 7 ((2 : ℂ)/1)) (a4Slice_smooth 7 ((2 : ℂ)/1)) (by
    intro v hv
    have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((2 : ℂ)/1) v t i k) 0 0 := by
      have he := hv (indexedRow8 i,indexedRow8 k)
      simpa only [a4SliceResidual,a4Slice_line,a4Commutator8] using he
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_2_1 v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [a4Slice_zero] using h

theorem a4Slice_local_8_neg1_1  :
    ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual 7 ((-1 : ℂ)/1) v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (a4SliceResidual 7 ((-1 : ℂ)/1)) (a4Slice_smooth 7 ((-1 : ℂ)/1)) (by
    intro v hv
    have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((-1 : ℂ)/1) v t i k) 0 0 := by
      have he := hv (indexedRow8 i,indexedRow8 k)
      simpa only [a4SliceResidual,a4Slice_line,a4Commutator8] using he
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_neg1_1 v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [a4Slice_zero] using h

theorem a4Slice_local_8_1_3  :
    ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual 7 ((1 : ℂ)/3) v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (a4SliceResidual 7 ((1 : ℂ)/3)) (a4Slice_smooth 7 ((1 : ℂ)/3)) (by
    intro v hv
    have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((1 : ℂ)/3) v t i k) 0 0 := by
      have he := hv (indexedRow8 i,indexedRow8 k)
      simpa only [a4SliceResidual,a4Slice_line,a4Commutator8] using he
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_1_3 v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [a4Slice_zero] using h

theorem a4Slice_local_8_neg1_4  :
    ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual 7 ((-1 : ℂ)/4) v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (a4SliceResidual 7 ((-1 : ℂ)/4)) (a4Slice_smooth 7 ((-1 : ℂ)/4)) (by
    intro v hv
    have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((-1 : ℂ)/4) v t i k) 0 0 := by
      have he := hv (indexedRow8 i,indexedRow8 k)
      simpa only [a4SliceResidual,a4Slice_line,a4Commutator8] using he
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_neg1_4 v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [a4Slice_zero] using h

theorem a4Slice_local_8_7_5  :
    ∀ᶠ v in 𝓝 (0 : Fin 8 → ℂ), a4SliceResidual 7 ((7 : ℂ)/5) v = 0 → v = 0 := by
  have h := local_fibre_of_directional_kernel (a4SliceResidual 7 ((7 : ℂ)/5)) (a4Slice_smooth 7 ((7 : ℂ)/5)) (by
    intro v hv
    have hk (i k : Fin 94) : HasDerivAt (fun t => a4Commutator8 ((7 : ℂ)/5) v t i k) 0 0 := by
      have he := hv (indexedRow8 i,indexedRow8 k)
      simpa only [a4SliceResidual,a4Slice_line,a4Commutator8] using he
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a4ActualRank8_7_5 v hk
    funext i
    fin_cases i <;> assumption)
  simpa only [a4Slice_zero] using h

end Paper.Transfer
