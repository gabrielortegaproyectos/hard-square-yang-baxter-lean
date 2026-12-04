import Paper.Sections.OriginalChecksExact
import Paper.Sections.BinaryCommutationComplete4
import Paper.Sections.TransferAnalyticContinuation
import Paper.Sections.TransferDiagonalReduction
import Paper.Sections.HeightProbeWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Paper.OriginalChecks

open Paper.FaceEquation

/-- The five staggered linear combinations in the original computation,
without assuming any Yang--Baxter residual vanishes. -/
theorem staggered_combinations {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    let e := staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho
    rho 0 * B 1 * (p 0 6*r 0 5-A 0*p 0 1*r 0 0) =
      A 0*e 0 0 0 1 0 0 0-e 0 0 0 1 0 1 0 ∧
    B 1*(p 0 1*r 0 6-D 0*p 0 0*r 0 5) =
      e 1 0 1 0 1 0 0-D 0*e 1 0 0 0 1 0 0 ∧
    B 1*C 1*(p 0 6*r 0 6-D 0*p 0 5*r 0 5) =
      e 1 0 1 0 1 0 1-D 0*e 1 0 0 0 1 0 1 ∧
    rho 0*p 0 5*r 0 5-A 0*p 1 0*r 1 0-A 0*D 0*p 1 3*r 1 2 =
      -e 0 0 0 0 0 1 0 ∧
    p 1 0*r 1 0+D 0*p 1 3*r 1 2-rho 0*p 0 0*r 0 0-rho 0*A 1*p 0 2*r 0 3 =
      e 0 0 0 0 0 0 0 := by
  dsimp only
  rw [staggered_boundary_0_001000,staggered_boundary_0_001010,
    staggered_boundary_1_010100,staggered_boundary_1_000100,
    staggered_boundary_1_010101,staggered_boundary_1_000101,
    staggered_boundary_0_000010,staggered_boundary_0_000000]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

/-- The eight permutations of the square in the order of the ancillary script. -/
def squarePerm : Fin 8 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![2,0,3,1],![3,2,1,0],![1,3,0,2],
    ![1,0,3,2],![2,3,0,1],![0,2,1,3],![3,1,2,0]]

def sevenFaceBits : Fin 7 → Fin 4 → Bit :=
  ![![0,0,0,0],![0,0,0,1],![0,0,1,0],![0,1,0,0],
    ![0,1,1,0],![1,0,0,0],![1,0,0,1]]

def faceHeight (t : Bit) (j : Fin 7) (k : Fin 4) : Bit × Bit :=
  (if k=0 ∨ k=3 then t else 1-t,sevenFaceBits j k)

def squareType (g : Fin 8) (t : Bit) : Bit :=
  if squarePerm g 0=0 ∨ squarePerm g 0=3 then t else 1-t

def squareFaceIndex (g : Fin 8) (j : Fin 7) : Fin 7 :=
  (faceIndex (sevenFaceBits j (squarePerm g 0)) (sevenFaceBits j (squarePerm g 1))
    (sevenFaceBits j (squarePerm g 2)) (sevenFaceBits j (squarePerm g 3))).getD 0

def squareWeights {K : Type*} [Zero K] (w : Types K) (g : Fin 8) (t : Bit) (j : Fin 7) : K :=
  lift w (faceHeight t j (squarePerm g 0)) (faceHeight t j (squarePerm g 1))
    (faceHeight t j (squarePerm g 2)) (faceHeight t j (squarePerm g 3))

set_option maxHeartbeats 30000000 in
theorem squareWeights_relabel {K : Type*} [Zero K] (w : Types K) (g : Fin 8) (t : Bit) (j : Fin 7) :
    squareWeights w g t j = w (squareType g t) (squareFaceIndex g j) := by
  fin_cases g <;> fin_cases t <;> fin_cases j <;> rfl

set_option maxHeartbeats 12000000 in
theorem squareWeights_pure {K : Type*} [Field K] (s A B C D : Bit → K)
    (hn : ∀ t, s t≠0 ∧ A t≠0 ∧ B t≠0 ∧ C t≠0 ∧ D t≠0)
    (g : Fin 8) (t : Bit) :
    let w := squareWeights (fun t j => s t * pureFace (A t) (B t) (C t) (D t) j) g t
    w 0 = s (squareType g t) ∧ (∀ j, w j ≠ 0) ∧
      w 6*w 0=w 5*w 1 ∧ w 4*w 0=w 3*w 2 := by
  dsimp only
  simp_rw [squareWeights_relabel]
  have h0 := hn 0
  have h1 := hn 1
  refine ⟨?_,?_,?_,?_⟩
  · fin_cases g <;> fin_cases t <;> simp [squareType,squareFaceIndex,squarePerm,sevenFaceBits,faceIndex,pureFace]
  · intro j
    fin_cases g <;> fin_cases t <;> fin_cases j <;>
      simp [squareType,squareFaceIndex,squarePerm,sevenFaceBits,faceIndex,pureFace,h0,h1]
  · fin_cases g <;> fin_cases t <;>
      simp [squareType,squareFaceIndex,squarePerm,sevenFaceBits,faceIndex,pureFace] <;> ring
  · fin_cases g <;> fin_cases t <;>
      simp [squareType,squareFaceIndex,squarePerm,sevenFaceBits,faceIndex,pureFace] <;> ring

/-- Identify the positive golden ratio from the actual trigonometric RSOS
parameters; no numerical approximations enter the critical activity. -/
theorem critical_rsos_phi :
    let s := Real.sin (Real.pi/5)
    let phi := (1+Real.sqrt 5)/2
    s > 0 ∧ phi^2=phi+1 ∧ Real.sin (2*Real.pi/5)=phi*s ∧
      Real.sin (3*Real.pi/5)=phi*s ∧ Real.sin (4*Real.pi/5)=s ∧
      phi^5=(11+5*Real.sqrt 5)/2 := by
  dsimp only
  have hs : 0 < Real.sin (Real.pi/5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : ((1+Real.sqrt 5)/2)^2 = (1+Real.sqrt 5)/2+1 := by nlinarith
  have hd : Real.sin (2*Real.pi/5)=((1+Real.sqrt 5)/2)*Real.sin (Real.pi/5) := by
    rw [show 2*Real.pi/5=2*(Real.pi/5) by ring,Real.sin_two_mul,Real.cos_pi_div_five]
    ring
  refine ⟨hs,hp,hd,?_,?_,?_⟩
  · rw [show 3*Real.pi/5=Real.pi-2*Real.pi/5 by ring,Real.sin_pi_sub,hd]
  · rw [show 4*Real.pi/5=Real.pi-Real.pi/5 by ring,Real.sin_pi_sub]
  · have h3 : ((1+Real.sqrt 5)/2)^3=2*((1+Real.sqrt 5)/2)+1 := by
      linear_combination (((1+Real.sqrt 5)/2)+1)*hp
    have h4 : ((1+Real.sqrt 5)/2)^4=3*((1+Real.sqrt 5)/2)+2 := by
      linear_combination (((1+Real.sqrt 5)/2))*h3+2*hp
    have h5 : ((1+Real.sqrt 5)/2)^5=5*((1+Real.sqrt 5)/2)+3 := by
      linear_combination (((1+Real.sqrt 5)/2))*h4+3*hp
    linear_combination h5

end Paper.OriginalChecks

namespace Paper.HeightModel

open Paper.FaceEquation Paper.Height Paper.Transfer

private theorem smallNext {n : ℕ} (hn : 2 ≤ n+1) (i : Fin (n+1)) :
    (i+1).val = if i.val+1 < n+1 then i.val+1 else 0 := by
  rw [Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
  split
  · exact Nat.mod_eq_of_lt ‹i.val+1 < n+1›
  · have he : i.val+1=n+1 := by omega
    rw [he,Nat.mod_self]

private theorem smallCheckerRight {n : ℕ} (hn : 2 ≤ n+1) (he : Even (n+1)) (v : Torus n) :
    checker (right v) = 1-checker v := by
  obtain ⟨m,hm⟩ := he
  have hval := smallNext hn v.1
  change checkerNat (v.1+1).val v.2.val = 1-checkerNat v.1.val v.2.val
  rw [hval]
  split <;> apply Fin.ext
  all_goals simp [checkerNat, Fin.val_sub]
  all_goals omega

private theorem smallCheckerDown {n : ℕ} (hn : 2 ≤ n+1) (he : Even (n+1)) (v : Torus n) :
    checker (down v) = 1-checker v := by
  obtain ⟨m,hm⟩ := he
  have hval := smallNext hn v.2
  change checkerNat v.1.val (v.2+1).val = 1-checkerNat v.1.val v.2.val
  rw [hval]
  split <;> apply Fin.ext
  all_goals simp [checkerNat, Fin.val_sub]
  all_goals omega

private theorem smallTorusReachable {n : ℕ} (hn : 2≤n+1) (v : Torus n) :
    Relation.ReflTransGen edges ((0,0) : Torus n) v := by
  have hrow (i : ℕ) (hi : i<n+1) :
      Relation.ReflTransGen edges ((0,0) : Torus n) (⟨i,hi⟩,0) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have hi' : i<n+1 := by omega
      apply (ih hi').tail
      left
      apply Prod.ext
      · apply Fin.ext
        change i+1=( (⟨i,hi'⟩ : Fin (n+1))+1).val
        rw [smallNext hn]
        simp [show i+1<n+1 by omega]
      · rfl
  have hcol (i : Fin (n+1)) (j : ℕ) (hj : j<n+1) :
      Relation.ReflTransGen edges (i,0) (i,⟨j,hj⟩) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      have hj' : j<n+1 := by omega
      apply (ih hj').tail
      right
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change j+1=((⟨j,hj'⟩ : Fin (n+1))+1).val
        rw [smallNext hn]
        simp [show j+1<n+1 by omega]
  exact (hrow v.1.val v.1.isLt).trans (hcol v.1 v.2.val v.2.isLt)

private theorem smallCanonicalValid {n : ℕ} (hn : 2≤n+1) (he : Even (n+1))
    (x : Torus n → Bit) (hx : HardCore x) (t : Bit) :
    Valid fourAlphabet (occupationLift checker x t) := by
  have hp : ∀ u v : Torus n, edges u v → checker v=1-checker u := by
    intro u v h
    rcases h with rfl|rfl
    · exact smallCheckerRight hn he u
    · exact smallCheckerDown hn he u
  have hc : ∀ u v : Torus n, edges u v → ¬(x u=1 ∧ x v=1) := by
    intro u v h
    rcases h with rfl|rfl
    · exact (hx u).1
    · exact (hx u).2
  intro v
  exact ⟨occupationLift_edge checker x edges hp hc t v (right v) (Or.inl rfl),
    occupationLift_edge checker x edges hp hc t v (down v) (Or.inr rfl)⟩


/-- Actual torus configurations are cyclic sequences of compatible rows,
with the row enumeration transported by a genuine equivalence. -/
noncomputable def torusRowCodeEquiv {n m : ℕ} (E : Fin m ≃ Row n)
    (hc : ∀ i j, compatible (E i) (E j) ↔ binaryRankOK (n+1) i.val j.val=true) :
    {x : Torus n → Bit // HardCore x} ≃
      {r : Fin (n+1) → Fin m // ∀ j, binaryRankOK (n+1) (r j).val (r (j+1)).val=true} := by
  let row (x : {x : Torus n → Bit // HardCore x}) (j : Fin (n+1)) : Row n :=
    ⟨fun i => x.val (i,j),fun i => (x.property (i,j)).1⟩
  refine {
    toFun := fun x => ⟨fun j => E.symm (row x j),?_⟩
    invFun := fun r => ⟨fun v => (E (r.val v.2)).val v.1,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro j
    apply (hc _ _).mp
    rw [E.apply_symm_apply,E.apply_symm_apply]
    intro i
    exact (x.property (i,j)).2
  · intro v
    constructor
    · exact (E (r.val v.2)).property v.1
    · exact (hc _ _).mpr (r.property v.2) v.1
  · intro x
    apply Subtype.ext
    funext v
    change (E (E.symm (row x v.2))).val v.1 = x.val v
    rw [E.apply_symm_apply]
  · intro r
    apply Subtype.ext
    funext j
    apply E.injective
    rw [E.apply_symm_apply]

private def rowBits2 : Fin 3 → Fin 2 → Bit := ![![0,0],![1,0],![0,1]]
private theorem rowBits2_valid : ∀ i : Fin 3, RowValid (rowBits2 i) := by decide
private def actualRow2 (i : Fin 3) : Row 1 := ⟨rowBits2 i,rowBits2_valid i⟩
private theorem rowBits2_inj : Function.Injective actualRow2 := by unfold Function.Injective; decide
private theorem rowBits2_cover : ∀ r : Fin 2 → Bit, RowValid r → ∃ i : Fin 3,rowBits2 i=r := by decide
private noncomputable def rowEquiv2 : Fin 3 ≃ Row 1 :=
  Equiv.ofBijective actualRow2 ⟨rowBits2_inj,fun r => by
    obtain ⟨i,hi⟩ := rowBits2_cover r.val r.property
    exact ⟨i,Subtype.ext hi⟩⟩

private theorem rowCompat2 : ∀ i j : Fin 3,
    compatible (actualRow2 i) (actualRow2 j) ↔ binaryRankOK 2 i.val j.val=true := by decide
private def actualRow4 (i : Fin 7) : Row 3 := ⟨binaryRows4 i,binaryRows4_valid i⟩
private theorem rowCompat4 : ∀ i j : Fin 7,
    compatible (actualRow4 i) (actualRow4 j) ↔ binaryRankOK 4 i.val j.val=true := by decide

theorem hardCoreTorus2_card : Nat.card {x : Torus 1 → Bit // HardCore x} = 7 := by
  rw [Nat.card_congr (torusRowCodeEquiv rowEquiv2 rowCompat2),Nat.card_eq_fintype_card]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem hardCoreTorus4_card : Nat.card {x : Torus 3 → Bit // HardCore x} = 743 := by
  rw [Nat.card_congr (torusRowCodeEquiv rowEquiv4 rowCompat4),Nat.card_eq_fintype_card]
  decide

/-- This version of the fibre argument applies to all even side lengths
at least two, including the two small tori of the ancillary check. -/
noncomputable def smallFibreEquiv {n : ℕ} (hn : 2≤n+1) (he : Even (n+1))
    (x : Torus n → Bit) (hx : HardCore x) : Bit ≃ Fibre fourAlphabet x := by
  classical
  let f : Bit → Fibre fourAlphabet x :=
    fun t => ⟨occupationLift checker x t,smallCanonicalValid hn he x hx t,fun _=>rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (occupationLifts_distinct checker x h')
    · exact False.elim (occupationLifts_distinct checker x h'.symm)
    · rfl
  · intro h
    have hp : ∀ u v : Torus n, edges u v → checker v=1-checker u := by
      intro u v hv
      rcases hv with rfl|rfl
      · exact smallCheckerRight hn he u
      · exact smallCheckerDown hn he u
    have ha : ∀ u v : Torus n, edges u v → (h.val v).1=1-(h.val u).1 := by
      intro u v hv
      rcases hv with rfl|rfl
      · exact (h.property.1 u).1.1
      · exact (h.property.1 u).2.1
    obtain ⟨t,ht⟩ := occupationLift_complete_of_reachable edges (0,0) checker x
      hp (smallTorusReachable hn) h.val h.property.2 ha
    exact ⟨t,Subtype.ext ht.symm⟩

theorem smallFibre_card {n : ℕ} (hn : 2≤n+1) (he : Even (n+1))
    (x : Torus n → Bit) (hx : HardCore x) : Nat.card (Fibre fourAlphabet x)=2 := by
  rw [←Nat.card_congr (smallFibreEquiv hn he x hx)]
  exact Nat.card_fin 2

/-- Reflection on the height path swaps parity and fixes the occupation. -/
def smallReflection (h : Bit × Bit) : Bit × Bit := (1-h.1,h.2)

theorem smallFibre_reflection {n : ℕ} (x : Torus n → Bit) :
    (fun v => smallReflection (occupationLift checker x 0 v)) =
      occupationLift checker x 1 := by
  funext v
  change (1 - (checker v + 0), x v) = (checker v + 1, x v)
  generalize checker v = p
  fin_cases p <;> rfl

noncomputable def smallHeightEquiv {n : ℕ} (hn : 2≤n+1) (he : Even (n+1)) :
    ({x : Torus n → Bit // HardCore x} × Bit) ≃
      {h : Torus n → Bit × Bit // Valid fourAlphabet h} := by
  let f : ({x : Torus n → Bit // HardCore x} × Bit) →
      {h : Torus n → Bit × Bit // Valid fourAlphabet h} :=
    fun p => ⟨occupationLift checker p.1.val p.2,smallCanonicalValid hn he p.1.val p.1.property p.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    have heq : occupationLift checker x.val a = occupationLift checker y.val b := congrArg Subtype.val h
    have hx : x=y := by
      apply Subtype.ext
      funext v
      exact congrArg (fun h : Torus n → Bit × Bit => (h v).2) heq
    subst y
    have hab : a=b := by
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (occupationLifts_distinct checker x.val heq)
      · exact False.elim (occupationLifts_distinct checker x.val heq.symm)
      · rfl
    subst b
    rfl
  · intro h
    let x : Torus n → Bit := fun v => (h.val v).2
    have hx : HardCore x := fun v => ⟨(h.property v).1.2,(h.property v).2.2⟩
    let q : Fibre fourAlphabet x := ⟨h.val,h.property,fun _=>rfl⟩
    obtain ⟨t,ht⟩ := (smallFibreEquiv hn he x hx).surjective q
    have hv := congrArg (fun y : Fibre fourAlphabet x => y.val) ht
    exact ⟨(⟨x,hx⟩,t),Subtype.ext hv⟩

theorem heightTorus2_card : Nat.card {h : Torus 1 → Bit × Bit // Valid fourAlphabet h}=14 := by
  rw [←Nat.card_congr (smallHeightEquiv (n:=1) (by decide) (by decide)),Nat.card_prod,
    hardCoreTorus2_card,Nat.card_fin]

theorem heightTorus4_card : Nat.card {h : Torus 3 → Bit × Bit // Valid fourAlphabet h}=1486 := by
  rw [←Nat.card_congr (smallHeightEquiv (n:=3) (by decide) (by decide)),Nat.card_prod,
    hardCoreTorus4_card,Nat.card_fin]

end Paper.HeightModel

namespace Paper.Transfer

open Paper.FaceEquation

/-- A one-row strip with the starting parity fixed. -/
noncomputable def parityStrip {n : ℕ} (W : Types ℂ) (p : Bit) : Matrix (Row n) (Row n) ℂ :=
  fun x y => staggeredTransfer W (x,1-p) (y,p)

theorem staggeredSquare_entry {n : ℕ} (W : Types ℂ) (p : Bit) (x y : Row n) :
    ((staggeredTransfer W * staggeredTransfer W) : Matrix (Row n × Bit) (Row n × Bit) ℂ) (x,p) (y,p) =
      ((parityStrip W (1-p) * parityStrip W p) : Matrix (Row n) (Row n) ℂ) x y := by
  classical
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  apply Finset.sum_congr rfl
  intro j _
  fin_cases p <;> simp [parityStrip,staggeredTransfer]

theorem canonical_parityStrip {n : ℕ} (z : ℂ) (p : Bit) :
    parityStrip (n:=n) (canonicalA4 z) p = transfer (pureFace z 1 1 1) := by
  ext x y
  change staggeredTransfer (fun _ => pureFace z 1 1 1) (x,1-p) (y,p) = _
  rw [canonical_staggered_entry,pure_transfer_entry]
  simp

theorem stripType4_flip : ∀ (t : Bit) (i : Fin 4),
    stripType t (i+1)=1-stripType t i := by decide

theorem stripScale4 (s : Bit → ℂ) (t : Bit) :
    (∏ i : Fin 4,s (stripType t i))=(s 0*s 1)^2 := by
  fin_cases t <;> simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  · change s 0*(s 1*(s 0*(s 1*1)))=_
    ring
  · change s 1*(s 0*(s 1*(s 0*1)))=_
    ring

/-- Exact two-row similarity on the actual matrix. No symbolic division
by varying weights or enumeration of individual matrix entries is needed. -/
theorem pure_two_row_similarity {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1)=1-stripType t i)
    (hscale : ∀ (s : Bit → ℂ) (t : Bit),
      (∏ i : Fin (n+1),s (stripType t i))=(s 0*s 1)^((n+1)/2))
    (A B C D : Bit → ℂ) (z : ℂ)
    (hB : ∀ t, B t≠0) (hC : ∀ t, C t≠0) (hD : ∀ t,D t≠0)
    (ha : ∀ t,A t*B (1-t)*C (1-t)*D t=z) :
    let Q : Types ℂ := fun t => pureFace (A t) (B t) (C t) (D t)
    rowConjugate (fun x : Row n => a4RowDiagonal (a4DiagFactor C D) (x,0))
      (parityStrip Q 1 * parityStrip Q 0) =
      transfer (pureFace z 1 1 1) * transfer (pureFace z 1 1 1) := by
  classical
  dsimp only
  let Q : Types ℂ := fun t => pureFace (A t) (B t) (C t) (D t)
  let d : Row n × Bit → ℂ := a4RowDiagonal (a4DiagFactor C D)
  have hd : ∀ x, d x≠0 := a4RowDiagonal_ne _ (fun t => mul_ne_zero (hC (1-t)) (hD t))
  have hq : a4Transport (fun _=>1) B C D Q=canonicalA4 z := by
    simpa [Q] using a4Transport_canonical (fun _=>1) A B C D z (fun _=>one_ne_zero) hB hC hD ha
  have ht : staggeredTransfer (n:=n) (canonicalA4 z) =
      staggeredConjugate d (staggeredTransfer Q) := by
    have he := a4Transport_matrix hflip hscale (fun _=>1) B C D hB hC hD Q
    rw [hq] at he
    simpa [a4TransportScale,d] using he
  have hs : staggeredConjugate d (staggeredTransfer Q * staggeredTransfer Q) =
      staggeredTransfer (canonicalA4 z) * staggeredTransfer (canonicalA4 z) := by
    rw [staggeredConjugate_mul d hd,←ht]
  ext x y
  have he := congrFun (congrFun hs (x,0)) (y,0)
  change (d (x,0))⁻¹ * ((staggeredTransfer Q * staggeredTransfer Q) : Matrix (Row n × Bit) (Row n × Bit) ℂ) (x,0) (y,0) * d (y,0) =
    ((staggeredTransfer (canonicalA4 z)*staggeredTransfer (canonicalA4 z)) : Matrix (Row n × Bit) (Row n × Bit) ℂ) (x,0) (y,0) at he
  rw [staggeredSquare_entry,staggeredSquare_entry,canonical_parityStrip,canonical_parityStrip] at he
  exact he

theorem pure_two_row_similarity4 (A B C D : Bit → ℂ) (z : ℂ)
    (hB : ∀ t, B t≠0) (hC : ∀ t, C t≠0) (hD : ∀ t,D t≠0)
    (ha : ∀ t,A t*B (1-t)*C (1-t)*D t=z) :
    let Q : Types ℂ := fun t => pureFace (A t) (B t) (C t) (D t)
    rowConjugate (fun x : Row 3 => a4RowDiagonal (a4DiagFactor C D) (x,0))
      (parityStrip Q 1 * parityStrip Q 0) =
      transfer (pureFace z 1 1 1) * transfer (pureFace z 1 1 1) :=
  pure_two_row_similarity stripType4_flip stripScale4 A B C D z hB hC hD ha

theorem pure_two_row_similarity6 (A B C D : Bit → ℂ) (z : ℂ)
    (hB : ∀ t, B t≠0) (hC : ∀ t, C t≠0) (hD : ∀ t,D t≠0)
    (ha : ∀ t,A t*B (1-t)*C (1-t)*D t=z) :
    let Q : Types ℂ := fun t => pureFace (A t) (B t) (C t) (D t)
    rowConjugate (fun x : Row 5 => a4RowDiagonal (a4DiagFactor C D) (x,0))
      (parityStrip Q 1 * parityStrip Q 0) =
      transfer (pureFace z 1 1 1) * transfer (pureFace z 1 1 1) :=
  pure_two_row_similarity stripType6_flip stripScale6 A B C D z hB hC hD ha

end Paper.Transfer
