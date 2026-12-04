import Paper.Sections.HeightProbeWeights
import Paper.Sections.AnalyticObstruction

namespace Paper.HeightModel

open Paper.FaceEquation Paper.Height

/-- Prop. B.2, necessity from the actual sum on every hard-core occupation
    of one even torus of side at least six. The probe equations are derived. -/
theorem fibre_sums_pure {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    (W : Types ℂ) (z : ℂ)
    (h : FibrePresents fourAlphabet (lift W) n z) : PureStaggered W z := by
  obtain ⟨hz,c,hc,hf⟩ := h
  let E := scaleProduct (n:=n) (fun t=>W t 0) 0
  have hE : 2*E=c := by
    have hh := hf (probe 0) (probe_valid hn 0)
    rw [fibre_two_terms hn he W _ (probe_valid hn 0),
      empty_product hn he W 0,empty_product hn he W 1,
      ← scale_shift hn he,probe_count hn] at hh
    change E+E=c*z^0 at hh
    simpa [two_mul] using hh
  have hEn : E≠0 := by
    intro hh
    rw [hh,mul_zero] at hE
    exact hc hE.symm
  have h0 (t : Bit) : W t 0≠0 := by
    intro hh
    exact hEn (scale_zero_of_entry hn (fun u=>W u 0) t hh)
  let s : Bit→ℂ := fun t=>W t 0
  let w : Types ℂ := fun t i=>W t i/W t 0
  have hw (t : Bit) : w t 0=1 := div_self (h0 t)
  have hW : W=fun t i=>s t*w t i := by
    funext t i
    change W t i=W t 0*(W t i/W t 0)
    field_simp [h0 t]
  have hnrm (k : Fin 7) :
      expectedWeight w 0 k+expectedWeight w 1 k=2*z^(expectedCount k) := by
    have hh := hf (probe k) (probe_valid hn k)
    rw [fibre_two_terms hn he W _ (probe_valid hn k),hW,
      scaled_probe_product hn he s w k 0,scaled_probe_product hn he s w k 1,
      probe_evaluation hn he w hw k 0,probe_evaluation hn he w hw k 1,
      ← scale_shift hn he s,probe_count hn,← hE] at hh
    change E*expectedWeight w 0 k+E*expectedWeight w 1 k=
      (2*E)*z^(expectedCount k) at hh
    have hh' : E*(expectedWeight w 0 k+expectedWeight w 1 k-
      2*z^(expectedCount k))=0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hEn)
  have hsingle : TwoCopies (siteWeight w) z := by
    constructor
    · simpa [expectedWeight,expectedCount] using hnrm 1
    · simpa [expectedWeight,expectedCount] using hnrm 2
  have hdown : TwoCopies (downWeight w) (z^2) := by
    constructor
    · simpa [expectedWeight,expectedCount] using hnrm 3
    · simpa [expectedWeight,expectedCount,← pow_mul] using hnrm 4
  have hup : TwoCopies (upWeight w) (z^2) := by
    constructor
    · simpa [expectedWeight,expectedCount] using hnrm 5
    · simpa [expectedWeight,expectedCount,← pow_mul] using hnrm 6
  obtain ⟨A,B,C,D,hcorner,hact,hface⟩ :=
    normalized_pure_from_probes w z hz hw hsingle hdown hup
  refine ⟨s,A,B,C,D,fun t=>⟨h0 t,hcorner t⟩,hact,?_⟩
  funext t i
  calc
    W t i = s t*w t i := congrArg (fun W : Types ℂ=>W t i) hW
    _ = s t*pureFace (A t) (B t) (C t) (D t) i :=
      congrArg (fun v : BinaryWeights ℂ=>s t*v i) (hface t)

/-- Configuration-by-configuration presentations imply the fibre-sum
    condition on the six-by-six torus, because the two actual lifts exhaust it. -/
theorem presents_four_fibre (W : Types ℂ) (z : ℂ)
    (h : Presents fourAlphabet (lift W) z) :
    FibrePresents fourAlphabet (lift W) 5 z := by
  obtain ⟨hz,c,hc,hp⟩ := h
  refine ⟨hz,2*c^36,mul_ne_zero (by norm_num) (pow_ne_zero _ hc),?_⟩
  intro x hx
  have hn : 6≤5+1 := by decide
  have he : Even (5+1) := by decide
  rw [fibre_two_terms hn he W x hx]
  have h0 := hp 5 (by exact ⟨by decide, ⟨3, rfl⟩⟩) (occupationLift checker x 0) (canonical_valid hn he x hx 0)
  have h1 := hp 5 (by exact ⟨by decide, ⟨3, rfl⟩⟩) (occupationLift checker x 1) (canonical_valid hn he x hx 1)
  change faceProduct (lift W) (occupationLift checker x 0)=c^36*z^(OccupiedCount x) at h0
  change faceProduct (lift W) (occupationLift checker x 1)=c^36*z^(OccupiedCount x) at h1
  rw [h0,h1]
  ring

theorem presents_four_pure (W : Types ℂ) (z : ℂ)
    (h : Presents fourAlphabet (lift W) z) : PureStaggered W z :=
  fibre_sums_pure (n:=5) (by decide) (by decide) W z (presents_four_fibre W z h)

/-- The two lifts of an unstaggered weight have exactly the original
    binary face product. This uses the real periodic checkerboard. -/
theorem constant_lift_product {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    (W : BinaryWeights ℂ) (x : Torus n→Bit) (t : Bit) :
    faceProduct (lift (fun _=>W)) (occupationLift checker x t)=
      faceProduct (binary W) x := by
  unfold faceProduct
  apply Finset.prod_congr rfl
  intro v _
  have hr := checker_right hn he v
  have hd := checker_down hn he v
  have hdiag : checker (diagonal v)=checker v := by
    unfold diagonal
    rw [checker_down hn he,hr]
    generalize checker v=k
    fin_cases k <;> decide
  have hflip (a : Bit) : (1-a)+t=1-(a+t) := by
    fin_cases a <;> fin_cases t <;> decide
  dsimp only [occupationLift]
  rw [hr,hd,hdiag,hflip]
  simp [lift]

/-- A binary fibre consists of its single occupation configuration. -/
theorem binary_fibre_single {n : ℕ} (W : BinaryWeights ℂ)
    (x : Torus n→Bit) (hx : HardCore x) :
    fibreProduct binaryAlphabet (binary W) x=faceProduct (binary W) x := by
  classical
  unfold fibreProduct
  let h : Fibre binaryAlphabet x := ⟨x,hx,fun _=>rfl⟩
  rw [Finset.sum_eq_single h]
  · intro b _ hne
    exfalso
    apply hne
    apply Subtype.ext
    funext v
    exact b.property.2 v
  · simp

theorem binary_fibre_to_staggered {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    (W : BinaryWeights ℂ) (z : ℂ)
    (h : FibrePresents binaryAlphabet (binary W) n z) :
    FibrePresents fourAlphabet (lift (fun _=>W)) n z := by
  obtain ⟨hz,c,hc,hf⟩ := h
  refine ⟨hz,2*c,mul_ne_zero (by norm_num) hc,?_⟩
  intro x hx
  rw [fibre_two_terms hn he _ x hx,constant_lift_product hn he,
    constant_lift_product hn he]
  have hh := hf x hx
  rw [binary_fibre_single W x hx] at hh
  rw [hh]
  ring

theorem binary_pure_of_unstaggered (W : BinaryWeights ℂ) (z : ℂ)
    (h : PureStaggered (fun _=>W) z) : PureBinary W z := by
  obtain ⟨s,A,B,C,D,hn,ha,hW⟩ := h
  have hentry (t : Bit) (i : Fin 7) :
      W i=s t*pureFace (A t) (B t) (C t) (D t) i :=
    congrArg (fun w : Types ℂ=>w t i) hW
  have hs : s 0=s 1 := by
    have e := (hentry 0 0).symm.trans (hentry 1 0)
    simpa [pureFace] using e
  have hB : B 0=B 1 := by
    have e := (hentry 0 3).symm.trans (hentry 1 3)
    have eq : s 0*B 0=s 0*B 1 := by simpa [pureFace,← hs] using e
    exact mul_left_cancel₀ (hn 0).1 eq
  have hC : C 0=C 1 := by
    have e := (hentry 0 2).symm.trans (hentry 1 2)
    have eq : s 0*C 0=s 0*C 1 := by simpa [pureFace,← hs] using e
    exact mul_left_cancel₀ (hn 0).1 eq
  have hz := ha 0
  change A 0*B 1*C 1*D 0=z at hz
  rw [← hB,← hC] at hz
  refine ⟨s 0,A 0,B 0,C 0,D 0,(hn 0).1,(hn 0).2.1,(hn 0).2.2.1,
    (hn 0).2.2.2.1,(hn 0).2.2.2.2,hz,?_⟩
  funext i
  exact hentry 0 i

theorem fibre_binary_pure {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    (W : BinaryWeights ℂ) (z : ℂ)
    (h : FibrePresents binaryAlphabet (binary W) n z) : PureBinary W z :=
  binary_pure_of_unstaggered W z
    (fibre_sums_pure hn he (fun _=>W) z (binary_fibre_to_staggered hn he W z h))

theorem presents_binary_fibre (W : BinaryWeights ℂ) (z : ℂ)
    (h : Presents binaryAlphabet (binary W) z) :
    FibrePresents binaryAlphabet (binary W) 5 z := by
  obtain ⟨hz,c,hc,hp⟩ := h
  refine ⟨hz,c^36,pow_ne_zero _ hc,?_⟩
  intro x hx
  rw [binary_fibre_single W x hx]
  exact hp 5 (by exact ⟨by decide, ⟨3, rfl⟩⟩) x hx

theorem presents_binary_pure (W : BinaryWeights ℂ) (z : ℂ)
    (h : Presents binaryAlphabet (binary W) z) : PureBinary W z :=
  fibre_binary_pure (n:=5) (by decide) (by decide) W z (presents_binary_fibre W z h)

end Paper.HeightModel
