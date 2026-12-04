import Paper.Sections.TransferGaugeRigidity
import Mathlib.Analysis.Analytic.Uniqueness

namespace Paper.Transfer

open Paper.FaceEquation
open Filter
open scoped Topology

/-- Every entry of the staggered transfer is analytic in an analytic family
of the fourteen face weights, including weights that vanish. -/
theorem staggeredTransfer_entry_analytic {n : ℕ} {U : Set ℂ}
    (W : ℂ → Types ℂ)
    (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    (x y : Row n × Bit) :
    AnalyticOnNhd ℂ (fun u => staggeredTransfer (W u) x y) U := by
  classical
  intro u hu
  by_cases hp : x.2 = 1-y.2
  · have hf (i : Fin (n+1)) : AnalyticAt ℂ
        (fun v => binary (W v (y.2+⟨i.val%2,Nat.mod_lt _ (by decide)⟩))
          (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))) u := by
      unfold binary
      cases he : faceIndex (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1)) with
      | none => simpa only [he,Option.elim_none] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u)
      | some j => simpa only [he,Option.elim_some] using hW _ j u hu
    let F (i : Fin (n+1)) (v : ℂ) := binary
      (W v (y.2+⟨i.val%2,Nat.mod_lt _ (by decide)⟩))
      (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))
    have hprod (S : Finset (Fin (n+1))) :
        AnalyticAt ℂ (fun v => ∏ i ∈ S, F i v) u := by
      induction S using Finset.induction_on with
      | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) u)
      | @insert i S hi ih =>
        rw [show (fun v => ∏ j ∈ insert i S, F j v) = (fun v => F i v * ∏ j ∈ S, F j v) by
          funext v
          rw [Finset.prod_insert hi]]
        exact (hf i).mul ih
    simpa only [staggeredTransfer,if_pos hp,F] using hprod Finset.univ
  · simpa only [staggeredTransfer,if_neg hp] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u)

/-- The empty row fixes a nonzero matrix entry and thus an unambiguous
scalar for the analytic continuation. -/
def emptyTransferRow (n : ℕ) : Row n :=
  ⟨fun _ => 0, by intro i; simp⟩

theorem canonicalA4_empty_entry (n : ℕ) (z : ℂ) :
    staggeredTransfer (canonicalA4 z) (emptyTransferRow n,1) (emptyTransferRow n,0) = 1 := by
  simp [staggeredTransfer,canonicalA4,emptyTransferRow,binary,faceIndex,pureFace]

/-- A local proportionality theorem extends over a connected open
rapidity domain by applying the identity theorem to every matrix entry.
No division by a varying weight is necessary. -/
theorem a4AnalyticOrbit_of_local (n : ℕ) (z : ℂ)
    (hlocal : ∀ᶠ V in 𝓝 (canonicalA4 z),
      (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer V =
       staggeredTransfer V * staggeredTransfer (canonicalA4 z)) →
        ∃ k : ℂ, staggeredTransfer (n:=n) V = k • staggeredTransfer (canonicalA4 z))
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = canonicalA4 z)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer (canonicalA4 z)) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=n) (W u) = k u • staggeredTransfer (canonicalA4 z) := by
  classical
  let a : Row n × Bit := (emptyTransferRow n,1)
  let b : Row n × Bit := (emptyTransferRow n,0)
  let Q := staggeredTransfer (n:=n) (canonicalA4 z)
  let k := fun u => staggeredTransfer (W u) a b
  have hQ : Q a b = 1 := canonicalA4_empty_entry n z
  have hk : AnalyticOnNhd ℂ k U := staggeredTransfer_entry_analytic W hW a b
  have hcont : ContinuousAt W p := by
    apply continuousAt_pi.mpr
    intro t
    apply continuousAt_pi.mpr
    intro j
    exact (hW t j p hp).continuousAt
  have hl : ∀ᶠ u in 𝓝 p, (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer (canonicalA4 z)) →
        ∃ c : ℂ, staggeredTransfer (n:=n) (W u) = c • staggeredTransfer (canonicalA4 z) := by
    have he : ∀ᶠ V in 𝓝 (W p), (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer V =
        staggeredTransfer V * staggeredTransfer (canonicalA4 z)) →
          ∃ c : ℂ, staggeredTransfer (n:=n) V = c • staggeredTransfer (canonicalA4 z) := by
      rw [hbase]
      exact hlocal
    exact hcont.eventually he
  refine ⟨k,hk,?_⟩
  intro u hu
  ext x y
  have hf := staggeredTransfer_entry_analytic W hW x y
  have hg : AnalyticOnNhd ℂ (fun v => k v * Q x y) U := by
    intro v hv
    exact (hk v hv).mul analyticAt_const
  have he : (fun v => staggeredTransfer (W v) x y) =ᶠ[𝓝 p]
      (fun v => k v * Q x y) := by
    filter_upwards [hl,hU.mem_nhds hp] with v hv hmem
    obtain ⟨c,hc⟩ := hv (hcomm v hmem)
    have hcv : staggeredTransfer (W v) = c • Q := hc
    have hkv : k v = c := by
      change staggeredTransfer (W v) a b = c
      rw [hcv]
      simp [Matrix.smul_apply,smul_eq_mul,hQ]
    rw [hcv,hkv]
    rfl
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hp he hu

theorem a4AnalyticOrbit6 (z : ℂ) (hz : z ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = canonicalA4 z)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=5) (canonicalA4 z) * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer (canonicalA4 z)) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=5) (W u) = k u • staggeredTransfer (canonicalA4 z) :=
  a4AnalyticOrbit_of_local 5 z (a4LocalOrbit6 z hz) hU hconn W hW hp hbase hcomm


/-- Entrywise diagonal conjugation on rows including the staggered type. -/
noncomputable def staggeredConjugate {n : ℕ} (d : Row n × Bit → ℂ)
    (M : Matrix (Row n × Bit) (Row n × Bit) ℂ) :
    Matrix (Row n × Bit) (Row n × Bit) ℂ :=
  fun x y => (d x)⁻¹ * M x y * d y

theorem staggeredConjugate_mul {n : ℕ} (d : Row n × Bit → ℂ)
    (hd : ∀ x, d x ≠ 0) (M N : Matrix (Row n × Bit) (Row n × Bit) ℂ) :
    staggeredConjugate d (M * N) = staggeredConjugate d M * staggeredConjugate d N := by
  classical
  ext x y
  simp only [staggeredConjugate,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd x,hd j]

theorem staggeredConjugate_injective {n : ℕ} (d : Row n × Bit → ℂ)
    (hd : ∀ x, d x ≠ 0) : Function.Injective (staggeredConjugate d) := by
  intro M N h
  ext x y
  have he := congrFun (congrFun h x) y
  change (d x)⁻¹ * M x y * d y = (d x)⁻¹ * N x y * d y at he
  exact (mul_left_cancel₀ (inv_ne_zero (hd x))) (mul_right_cancel₀ (hd y) he)

theorem staggeredConjugate_smul {n : ℕ} (d : Row n × Bit → ℂ) (k : ℂ)
    (M : Matrix (Row n × Bit) (Row n × Bit) ℂ) :
    staggeredConjugate d (k • M) = k • staggeredConjugate d M := by
  ext x y
  simp only [staggeredConjugate,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem staggeredScaledConjugate_cancel {n : ℕ} (d : Row n × Bit → ℂ)
    (hd : ∀ x, d x ≠ 0) (c k : ℂ) (hc : c ≠ 0)
    (M N : Matrix (Row n × Bit) (Row n × Bit) ℂ)
    (h : c • staggeredConjugate d M = k • (c • staggeredConjugate d N)) :
    M = k • N := by
  apply staggeredConjugate_injective d hd
  rw [staggeredConjugate_smul]
  have he : c • staggeredConjugate d M = c • (k • staggeredConjugate d N) := by
    simpa only [smul_smul,mul_comm k c] using h
  ext x y
  have hxy := congrFun (congrFun he x) y
  change c * staggeredConjugate d M x y = c * (k * staggeredConjugate d N x y) at hxy
  exact mul_left_cancel₀ hc hxy

private theorem stripType_other {n : ℕ} (t : Bit) (i : Fin (n+1)) :
    stripType (1-t) i = 1-stripType t i := by
  have h : ∀ a b : Bit, (1-a)+b = 1-(a+b) := by decide
  exact h t _

/-- The nonvanishing row factors depend on the type of each occupied site. -/
noncomputable def a4RowDiagonal {n : ℕ} (r : Bit → ℂ) (x : Row n × Bit) : ℂ :=
  ∏ i : Fin (n+1), (r (stripType x.2 i)) ^ (x.1.val i).val

theorem a4RowDiagonal_ne {n : ℕ} (r : Bit → ℂ) (hr : ∀ t, r t ≠ 0)
    (x : Row n × Bit) : a4RowDiagonal r x ≠ 0 := by
  unfold a4RowDiagonal
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hr _))

noncomputable def staggeredDiagonalTwist (r : Bit → ℂ) (W : Types ℂ) : Types ℂ :=
  fun t j => W t j * pureFace (r t) 1 (r (1-t))⁻¹ 1 j

theorem staggeredDiagonalTwist_local (r : Bit → ℂ) (W : Types ℂ)
    (t a b c d : Bit) :
    binary (staggeredDiagonalTwist r W t) a b c d =
      binary (W t) a b c d * ((r t)^a.val * (r (1-t))⁻¹ ^ c.val) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [staggeredDiagonalTwist,binary,faceIndex,pureFace]

/-- The twist realizes exactly the diagonal similarity on every transfer
entry, also for vanishing or forbidden face weights. -/
theorem staggeredDiagonalTwist_matrix {n : ℕ} (r : Bit → ℂ)
    (hr : ∀ t, r t ≠ 0) (W : Types ℂ) :
    staggeredTransfer (n:=n) (staggeredDiagonalTwist r W) =
      staggeredConjugate (a4RowDiagonal r) (staggeredTransfer W) := by
  classical
  ext x y
  change staggeredTransfer (staggeredDiagonalTwist r W) x y =
    (a4RowDiagonal r x)⁻¹ * staggeredTransfer W x y * a4RowDiagonal r y
  by_cases hp : x.2=1-y.2
  · simp only [staggeredTransfer,if_pos hp]
    change (∏ i : Fin (n+1), binary (staggeredDiagonalTwist r W (stripType y.2 i))
        (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))) = _
    simp_rw [staggeredDiagonalTwist_local,Finset.prod_mul_distrib]
    have htype (i : Fin (n+1)) : 1-stripType y.2 i = stripType x.2 i := by
      rw [hp,stripType_other]
    simp_rw [htype]
    have hinv : (∏ i : Fin (n+1), (r (stripType x.2 i))⁻¹ ^ (x.1.val i).val) =
        (a4RowDiagonal r x)⁻¹ := by
      apply mul_left_cancel₀ (a4RowDiagonal_ne r hr x)
      rw [mul_inv_cancel₀ (a4RowDiagonal_ne r hr x)]
      unfold a4RowDiagonal
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rw [← mul_pow,mul_inv_cancel₀ (hr _),one_pow]
    rw [hinv]
    simp only [a4RowDiagonal,stripType]
    ring
  · simp [staggeredTransfer,hp]

noncomputable def a4DiagFactor (C D : Bit → ℂ) (t : Bit) : ℂ :=
  C (1-t) * D t

/-- Fixed normalization determined by the reference pure presentation,
rather than by the varying weights. -/
noncomputable def a4Transport (s B C D : Bit → ℂ) (W : Types ℂ) : Types ℂ :=
  staggeredGauge (fun t => (s t)⁻¹) (fun t => (B t)⁻¹)
    (fun t => D (1-t)) (staggeredDiagonalTwist (a4DiagFactor C D) W)

theorem a4Transport_canonical (s A B C D : Bit → ℂ) (z : ℂ)
    (hs : ∀ t, s t ≠ 0) (hB : ∀ t, B t ≠ 0)
    (hC : ∀ t, C t ≠ 0) (hD : ∀ t, D t ≠ 0)
    (ha : ∀ t, A t * B (1-t) * C (1-t) * D t = z) :
    a4Transport s B C D (fun t j => s t * pureFace (A t) (B t) (C t) (D t) j) =
      canonicalA4 z := by
  funext t j
  rw [← ha t]
  fin_cases j <;>
    simp [a4Transport,staggeredGauge,staggeredDiagonalTwist,a4DiagFactor,
      canonicalA4,pureFace] <;>
    field_simp [hs t,hB t,hB (1-t),hC t,hC (1-t),hD t,hD (1-t)]

theorem a4Transport_continuous (s B C D : Bit → ℂ) :
    Continuous (a4Transport s B C D) := by
  apply continuous_pi
  intro t
  apply continuous_pi
  intro j
  have he : Continuous (fun W : Types ℂ => W t j) :=
    (continuous_apply j).comp (continuous_apply t)
  unfold a4Transport staggeredGauge staggeredDiagonalTwist
  exact (continuous_const.mul (he.mul continuous_const)).mul continuous_const

noncomputable def a4TransportScale (n : ℕ) (s : Bit → ℂ) : ℂ :=
  ((s 0)⁻¹ * (s 1)⁻¹)^((n+1)/2)

theorem a4Transport_matrix {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (hscale : ∀ (s : Bit → ℂ) (t : Bit),
      (∏ i : Fin (n+1), s (stripType t i)) = (s 0*s 1)^((n+1)/2))
    (s B C D : Bit → ℂ) (hB : ∀ t, B t ≠ 0)
    (hC : ∀ t, C t ≠ 0) (hD : ∀ t, D t ≠ 0)
    (W : Types ℂ) :
    staggeredTransfer (n:=n) (a4Transport s B C D W) =
      a4TransportScale n s •
        staggeredConjugate (a4RowDiagonal (a4DiagFactor C D)) (staggeredTransfer W) := by
  classical
  have hr : ∀ t, a4DiagFactor C D t ≠ 0 := fun t => mul_ne_zero (hC (1-t)) (hD t)
  ext x y
  rw [a4Transport,staggeredGauge_entry hflip _ _ _
    (fun t => inv_ne_zero (hB t)) (fun t => hD (1-t)),
    hscale (fun t => (s t)⁻¹) y.2,staggeredDiagonalTwist_matrix _ hr]
  rfl

/-- Transport local rigidity from the canonical pure weights to every
pure staggered presentation at the same activity. -/
theorem a4LocalOrbit_pure_of_canonical (n : ℕ) (z : ℂ) (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q z)
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (hscale : ∀ (s : Bit → ℂ) (t : Bit),
      (∏ i : Fin (n+1), s (stripType t i)) = (s 0*s 1)^((n+1)/2))
    (hlocal : ∀ᶠ V in 𝓝 (canonicalA4 z),
      (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer V =
       staggeredTransfer V * staggeredTransfer (canonicalA4 z)) →
        ∃ k : ℂ, staggeredTransfer (n:=n) V = k • staggeredTransfer (canonicalA4 z)) :
    ∀ᶠ W in 𝓝 Q, (staggeredTransfer (n:=n) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=n) W = k • staggeredTransfer Q := by
  classical
  obtain ⟨s,A,B,C,D,hn,ha,hQeq⟩ := hQ
  have hs : ∀ t, s t ≠ 0 := fun t => (hn t).1
  have hB : ∀ t, B t ≠ 0 := fun t => (hn t).2.2.1
  have hC : ∀ t, C t ≠ 0 := fun t => (hn t).2.2.2.1
  have hD : ∀ t, D t ≠ 0 := fun t => (hn t).2.2.2.2
  let F := a4Transport s B C D
  let c := a4TransportScale n s
  let d : Row n × Bit → ℂ := a4RowDiagonal (a4DiagFactor C D)
  have hd : ∀ x, d x ≠ 0 :=
    a4RowDiagonal_ne _ (fun t => mul_ne_zero (hC (1-t)) (hD t))
  have hc : c ≠ 0 := pow_ne_zero _ (mul_ne_zero (inv_ne_zero (hs 0)) (inv_ne_zero (hs 1)))
  have hFQ : F Q = canonicalA4 z := by
    rw [hQeq]
    exact a4Transport_canonical s A B C D z hs hB hC hD ha
  have ht (W : Types ℂ) : staggeredTransfer (n:=n) (F W) =
      c • staggeredConjugate d (staggeredTransfer W) :=
    a4Transport_matrix hflip hscale s B C D hB hC hD W
  have hcanon : staggeredTransfer (n:=n) (canonicalA4 z) =
      c • staggeredConjugate d (staggeredTransfer Q) := by
    simpa only [hFQ] using ht Q
  have hcont : ContinuousAt F Q := (a4Transport_continuous s B C D).continuousAt
  have hl : ∀ᶠ W in 𝓝 Q,
      (staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer (F W) =
       staggeredTransfer (F W) * staggeredTransfer (canonicalA4 z)) →
        ∃ k : ℂ, staggeredTransfer (n:=n) (F W) = k • staggeredTransfer (canonicalA4 z) :=
    hcont.eventually (by rw [hFQ]; exact hlocal)
  filter_upwards [hl] with W hW hcomm
  have hcommD : staggeredConjugate d (staggeredTransfer Q) *
      staggeredConjugate d (staggeredTransfer W) =
      staggeredConjugate d (staggeredTransfer W) * staggeredConjugate d (staggeredTransfer Q) := by
    rw [← staggeredConjugate_mul d hd,← staggeredConjugate_mul d hd,hcomm]
  have hcommF : staggeredTransfer (n:=n) (canonicalA4 z) * staggeredTransfer (F W) =
      staggeredTransfer (F W) * staggeredTransfer (canonicalA4 z) := by
    rw [hcanon,ht W]
    simp only [Matrix.smul_mul,Matrix.mul_smul,hcommD]
  obtain ⟨k,hk⟩ := hW hcommF
  rw [ht W,hcanon] at hk
  exact ⟨k,staggeredScaledConjugate_cancel d hd c k hc _ _ hk⟩

theorem a4LocalOrbit_pure6 (z : ℂ) (hz : z ≠ 0) (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q z) :
    ∀ᶠ W in 𝓝 Q, (staggeredTransfer (n:=5) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=5) W = k • staggeredTransfer Q :=
  a4LocalOrbit_pure_of_canonical 5 z Q hQ stripType6_flip stripScale6 (a4LocalOrbit6 z hz)

theorem pureStaggered_empty_ne (n : ℕ) (Q : Types ℂ) (z : ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q z) :
    staggeredTransfer Q (emptyTransferRow n,1) (emptyTransferRow n,0) ≠ 0 := by
  obtain ⟨s,A,B,C,D,hn,_,h⟩ := hQ
  rw [h]
  have he : staggeredTransfer (n:=n) (fun t j => s t * pureFace (A t) (B t) (C t) (D t) j)
      (emptyTransferRow n,1) (emptyTransferRow n,0) = ∏ i : Fin (n+1), s (stripType 0 i) := by
    have hp : (1 : Bit) = 1-0 := by decide
    simp only [staggeredTransfer,if_pos hp]
    apply Finset.prod_congr rfl
    intro i _
    change s (stripType 0 i) * 1 = s (stripType 0 i)
    exact mul_one _
  rw [he]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hn _).1)

/-- The scalar is normalized by one fixed nonzero entry of the reference
matrix, not by a varying weight. Zeros later in the family are harmless. -/
theorem a4AnalyticOrbit_of_pure_local (n : ℕ) (z : ℂ) (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q z)
    (hlocal : ∀ᶠ V in 𝓝 Q, (staggeredTransfer (n:=n) Q * staggeredTransfer V =
      staggeredTransfer V * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=n) V = k • staggeredTransfer Q)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = Q)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=n) Q * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer Q) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=n) (W u) = k u • staggeredTransfer Q := by
  classical
  let a : Row n × Bit := (emptyTransferRow n,1)
  let b : Row n × Bit := (emptyTransferRow n,0)
  let M := staggeredTransfer (n:=n) Q
  let k := fun u => staggeredTransfer (W u) a b * (M a b)⁻¹
  have hM : M a b ≠ 0 := pureStaggered_empty_ne n Q z hQ
  have hk : AnalyticOnNhd ℂ k U := by
    intro v hv
    exact (staggeredTransfer_entry_analytic W hW a b v hv).mul analyticAt_const
  have hcont : ContinuousAt W p := by
    apply continuousAt_pi.mpr
    intro t
    apply continuousAt_pi.mpr
    intro j
    exact (hW t j p hp).continuousAt
  have hl : ∀ᶠ u in 𝓝 p, (M * staggeredTransfer (W u) =
      staggeredTransfer (W u) * M) →
        ∃ c : ℂ, staggeredTransfer (n:=n) (W u) = c • M := by
    have he : ∀ᶠ V in 𝓝 (W p), (M * staggeredTransfer V = staggeredTransfer V * M) →
        ∃ c : ℂ, staggeredTransfer (n:=n) V = c • M := by
      rw [hbase]
      exact hlocal
    exact hcont.eventually he
  refine ⟨k,hk,?_⟩
  intro u hu
  ext x y
  have hf := staggeredTransfer_entry_analytic W hW x y
  have hg : AnalyticOnNhd ℂ (fun v => k v * M x y) U := by
    intro v hv
    exact (hk v hv).mul analyticAt_const
  have he : (fun v => staggeredTransfer (W v) x y) =ᶠ[𝓝 p]
      (fun v => k v * M x y) := by
    filter_upwards [hl,hU.mem_nhds hp] with v hv hmem
    obtain ⟨c,hc⟩ := hv (hcomm v hmem)
    have hkv : k v = c := by
      change staggeredTransfer (W v) a b * (M a b)⁻¹ = c
      rw [hc]
      simp [Matrix.smul_apply,smul_eq_mul,hM]
    rw [hc,hkv]
    rfl
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hp he hu

theorem a4AnalyticOrbit_pure6 (z : ℂ) (hz : z ≠ 0) (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q z)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = Q)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=5) Q * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer Q) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=5) (W u) = k u • staggeredTransfer Q :=
  a4AnalyticOrbit_of_pure_local 5 z Q hQ (a4LocalOrbit_pure6 z hz Q hQ)
    hU hconn W hW hp hbase hcomm

theorem a4LocalOrbit_pure8_2_1 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((2 : ℂ)/1)) :
    ∀ᶠ W in 𝓝 Q, (staggeredTransfer (n:=7) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer Q :=
  a4LocalOrbit_pure_of_canonical 7 ((2 : ℂ)/1) Q hQ stripType8_flip stripScale8 a4LocalOrbit8_2_1

theorem a4AnalyticOrbit_pure8_2_1 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((2 : ℂ)/1))
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = Q)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=7) Q * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer Q) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=7) (W u) = k u • staggeredTransfer Q :=
  a4AnalyticOrbit_of_pure_local 7 ((2 : ℂ)/1) Q hQ (a4LocalOrbit_pure8_2_1 Q hQ)
    hU hconn W hW hp hbase hcomm

theorem a4LocalOrbit_pure8_neg1_1 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((-1 : ℂ)/1)) :
    ∀ᶠ W in 𝓝 Q, (staggeredTransfer (n:=7) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer Q :=
  a4LocalOrbit_pure_of_canonical 7 ((-1 : ℂ)/1) Q hQ stripType8_flip stripScale8 a4LocalOrbit8_neg1_1

theorem a4AnalyticOrbit_pure8_neg1_1 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((-1 : ℂ)/1))
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = Q)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=7) Q * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer Q) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=7) (W u) = k u • staggeredTransfer Q :=
  a4AnalyticOrbit_of_pure_local 7 ((-1 : ℂ)/1) Q hQ (a4LocalOrbit_pure8_neg1_1 Q hQ)
    hU hconn W hW hp hbase hcomm

theorem a4LocalOrbit_pure8_1_3 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((1 : ℂ)/3)) :
    ∀ᶠ W in 𝓝 Q, (staggeredTransfer (n:=7) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer Q :=
  a4LocalOrbit_pure_of_canonical 7 ((1 : ℂ)/3) Q hQ stripType8_flip stripScale8 a4LocalOrbit8_1_3

theorem a4AnalyticOrbit_pure8_1_3 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((1 : ℂ)/3))
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = Q)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=7) Q * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer Q) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=7) (W u) = k u • staggeredTransfer Q :=
  a4AnalyticOrbit_of_pure_local 7 ((1 : ℂ)/3) Q hQ (a4LocalOrbit_pure8_1_3 Q hQ)
    hU hconn W hW hp hbase hcomm

theorem a4LocalOrbit_pure8_neg1_4 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((-1 : ℂ)/4)) :
    ∀ᶠ W in 𝓝 Q, (staggeredTransfer (n:=7) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer Q :=
  a4LocalOrbit_pure_of_canonical 7 ((-1 : ℂ)/4) Q hQ stripType8_flip stripScale8 a4LocalOrbit8_neg1_4

theorem a4AnalyticOrbit_pure8_neg1_4 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((-1 : ℂ)/4))
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = Q)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=7) Q * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer Q) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=7) (W u) = k u • staggeredTransfer Q :=
  a4AnalyticOrbit_of_pure_local 7 ((-1 : ℂ)/4) Q hQ (a4LocalOrbit_pure8_neg1_4 Q hQ)
    hU hconn W hW hp hbase hcomm

theorem a4LocalOrbit_pure8_7_5 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((7 : ℂ)/5)) :
    ∀ᶠ W in 𝓝 Q, (staggeredTransfer (n:=7) Q * staggeredTransfer W =
      staggeredTransfer W * staggeredTransfer Q) →
        ∃ k : ℂ, staggeredTransfer (n:=7) W = k • staggeredTransfer Q :=
  a4LocalOrbit_pure_of_canonical 7 ((7 : ℂ)/5) Q hQ stripType8_flip stripScale8 a4LocalOrbit8_7_5

theorem a4AnalyticOrbit_pure8_7_5 (Q : Types ℂ)
    (hQ : Paper.HeightModel.PureStaggered Q ((7 : ℂ)/5))
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (W : ℂ → Types ℂ) (hW : ∀ t j, AnalyticOnNhd ℂ (fun u => W u t j) U)
    {p : ℂ} (hp : p ∈ U) (hbase : W p = Q)
    (hcomm : ∀ u ∈ U, staggeredTransfer (n:=7) Q * staggeredTransfer (W u) =
      staggeredTransfer (W u) * staggeredTransfer Q) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k U ∧
      ∀ u ∈ U, staggeredTransfer (n:=7) (W u) = k u • staggeredTransfer Q :=
  a4AnalyticOrbit_of_pure_local 7 ((7 : ℂ)/5) Q hQ (a4LocalOrbit_pure8_7_5 Q hQ)
    hU hconn W hW hp hbase hcomm

end Paper.Transfer
