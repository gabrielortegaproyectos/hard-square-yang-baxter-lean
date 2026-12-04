import Paper.Sections.BinaryCommutation4

namespace Paper.Transfer

open Paper.FaceEquation

/-- Homogeneous invariants of the seven weights for a cyclic strip of length four.
The four alternatives are precisely the transfer matrices Q0, the two shifts,
or the zero matrix, after restoring the common factor x^2. -/
theorem binary4_invariant_classification (z x u v t f g : ℂ) (hz : z ≠ 0)
    (hfg : f*g = x*u*v*t)
    (hxfg : x = 0 → f = 0 ∧ g = 0)
    (h12 : x*(v-u*z)=0)
    (h46 : v^2-u^2*z^2=0)
    (h11 : -v*t*z+u*t*z^2+x*v-x*u*z=0)
    (h42 : -u*t*z+u*v*z-u^2*z+x*v=0)
    (h16 : v*t*z+v^2-u*v*z^2-x*u*z^2=0)
    (h10 : x^2-v*t-u*v+u^2*z^2-g-f-x*u+3*x*u*z=0)
    (h14 : t^2*z^2+2*v*t*z-v*t*z^2+v^2-g*z^2-f*z^2-x*u*z^2=0)
    (h40 : -t^2-2*u*t-u^2+u^2*z^2+2*x*u*z+x^2=0) :
    (u=x ∧ v=x*z ∧ t=x*z ∧ f=x^2*z ∧ g=x^2*z) ∨
    (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=x^2 ∧ g=0) ∨
    (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=0 ∧ g=x^2) ∨
    (x=0 ∧ u=0 ∧ v=0 ∧ t=0 ∧ f=0 ∧ g=0) := by
  have square_zero (a : ℂ) (h : a^2=0) : a=0 := by
    rw [pow_two] at h
    exact (mul_eq_zero.mp h).elim id id
  by_cases hx : x=0
  · obtain ⟨hf,hg⟩ := hxfg hx
    subst x
    subst f
    subst g
    by_cases hu : u=0
    · subst u
      have hv : v=0 := square_zero v (by linear_combination h46)
      have ht : t=0 := square_zero t (by linear_combination -h40)
      exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hv,ht,rfl,rfl⟩))
    · have ht0 : u*z*(t-(v-u))=0 := by linear_combination -h42
      have ht : t=v-u := sub_eq_zero.mp ((mul_eq_zero.mp ht0).resolve_left (mul_ne_zero hu hz))
      by_cases hv : v=u*z
      · have ht' : t=u*(z-1) := by rw [ht,hv]; ring
        rw [hv,ht'] at h14
        have hc : u^2*z^3=0 := by linear_combination h14
        exact False.elim ((mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hz)) hc)
      · have he : (v-u*z)*z*t=0 := by linear_combination -h11
        have ht' : t=0 := (mul_eq_zero.mp he).resolve_left
          (mul_ne_zero (sub_ne_zero.mpr hv) hz)
        rw [ht'] at h14
        have hv0 : v=0 := square_zero v (by linear_combination h14)
        exact False.elim (hu (by linear_combination ht - ht' + hv0))
  · have hv : v=u*z := sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hx)
    subst v
    by_cases hu : u=0
    · subst u
      have hs : f+g-x^2=0 := by linear_combination -h10
      have ht : t^2=x^2 := by linear_combination -h40
      have hp : f*g=0 := by linear_combination hfg
      rcases mul_eq_zero.mp hp with hf|hg
      · right; right; left
        exact ⟨rfl,zero_mul z,ht,hf,by linear_combination hs-hf⟩
      · right; left
        exact ⟨rfl,zero_mul z,ht,by linear_combination hs-hg,hg⟩
    · have hb0 : u*z^2*(t-x-u*(z-1))=0 := by linear_combination h16
      have hb : t-x-u*(z-1)=0 :=
        (mul_eq_zero.mp hb0).resolve_left (mul_ne_zero hu (pow_ne_zero _ hz))
      have he0 : z^2*(u^2+2*u*t-u*t*z+t^2-g-f-x*u)=0 := by
        linear_combination h14
      have he : u^2+2*u*t-u*t*z+t^2-g-f-x*u=0 :=
        (mul_eq_zero.mp he0).resolve_left (pow_ne_zero _ hz)
      have hu0 : u*z*(u-x)=0 := by
        linear_combination he-h10-(t+x+u*(z+1))*hb
      have hu' : u=x := sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left (mul_ne_zero hu hz))
      subst u
      have ht : t=x*z := by linear_combination hb
      subst t
      have hs : f+g-2*x^2*z=0 := by linear_combination -h10
      have hf0 : (f-x^2*z)^2=0 := by linear_combination f*hs-hfg
      have hf : f=x^2*z := sub_eq_zero.mp (square_zero _ hf0)
      have hg : g=x^2*z := by linear_combination hs-hf
      exact Or.inl ⟨rfl,rfl,rfl,hf,hg⟩

/-- Concrete transfer matrix in terms of the homogeneous strip invariants.
In particular it is independent of a choice of gauge or nonzero support. -/
noncomputable def binaryInvariantMatrix4 (x u v t f g : ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  ![![x^2,x*v,x*v,x*v,v^2,x*v,v^2],
    ![x*u,0,f,u*v,0,g,v*t],
    ![x*u,g,0,f,v*t,u*v,0],
    ![x*u,u*v,g,0,0,f,v*t],
    ![u^2,0,u*t,0,0,u*t,t^2],
    ![x*u,f,u*v,g,v*t,0,0],
    ![u^2,u*t,0,u*t,t^2,0,0]]

noncomputable def binaryInvariantComm4 (z x u v t f g : ℂ) :
    Matrix (Fin 7) (Fin 7) ℂ :=
  binaryInvariantMatrix4 1 1 z z z z * binaryInvariantMatrix4 x u v t f g -
    binaryInvariantMatrix4 x u v t f g * binaryInvariantMatrix4 1 1 z z z z

theorem binaryInvariantComm4_12 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 1 2 = x*(v-u*z) := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1) * (x*v)) + (((0) * (f)) + (((z) * (0)) + (((1*z) * (g)) + (((0) * (u*t)) + (((z) * (u*v)) + (((z*z) * (0)) + (0)))))))) - (((x*u) * (1*z)) + (((0) * (z)) + (((f) * (0)) + (((u*v) * (z)) + (((0) * (1*z)) + (((g) * (1*z)) + (((v*t) * (0)) + (0)))))))) = x*(v-u*z)
  ring

theorem binaryInvariantComm4_46 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 4 6 = v^2-u^2*z^2 := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1^2) * (v^2)) + (((0) * (v*t)) + (((1*z) * (0)) + (((0) * (v*t)) + (((0) * (t^2)) + (((1*z) * (0)) + (((z^2) * (0)) + (0)))))))) - (((u^2) * (z^2)) + (((0) * (z*z)) + (((u*t) * (0)) + (((0) * (z*z)) + (((0) * (z^2)) + (((u*t) * (0)) + (((t^2) * (0)) + (0)))))))) = v^2-u^2*z^2
  ring

theorem binaryInvariantComm4_11 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 1 1 = -v*t*z+u*t*z^2+x*v-x*u*z := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1) * (x*v)) + (((0) * (0)) + (((z) * (g)) + (((1*z) * (u*v)) + (((0) * (0)) + (((z) * (f)) + (((z*z) * (u*t)) + (0)))))))) - (((x*u) * (1*z)) + (((0) * (0)) + (((f) * (z)) + (((u*v) * (1*z)) + (((0) * (0)) + (((g) * (z)) + (((v*t) * (1*z)) + (0)))))))) = -v*t*z+u*t*z^2+x*v-x*u*z
  ring

theorem binaryInvariantComm4_42 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 4 2 = -u*t*z+u*v*z-u^2*z+x*v := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1^2) * (x*v)) + (((0) * (f)) + (((1*z) * (0)) + (((0) * (g)) + (((0) * (u*t)) + (((1*z) * (u*v)) + (((z^2) * (0)) + (0)))))))) - (((u^2) * (1*z)) + (((0) * (z)) + (((u*t) * (0)) + (((0) * (z)) + (((0) * (1*z)) + (((u*t) * (1*z)) + (((t^2) * (0)) + (0)))))))) = -u*t*z+u*v*z-u^2*z+x*v
  ring

theorem binaryInvariantComm4_16 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 1 6 = v*t*z+v^2-u*v*z^2-x*u*z^2 := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1) * (v^2)) + (((0) * (v*t)) + (((z) * (0)) + (((1*z) * (v*t)) + (((0) * (t^2)) + (((z) * (0)) + (((z*z) * (0)) + (0)))))))) - (((x*u) * (z^2)) + (((0) * (z*z)) + (((f) * (0)) + (((u*v) * (z*z)) + (((0) * (z^2)) + (((g) * (0)) + (((v*t) * (0)) + (0)))))))) = v*t*z+v^2-u*v*z^2-x*u*z^2
  ring

theorem binaryInvariantComm4_10 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 1 0 = x^2-v*t-u*v+u^2*z^2-g-f-x*u+3*x*u*z := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1) * (x^2)) + (((0) * (x*u)) + (((z) * (x*u)) + (((1*z) * (x*u)) + (((0) * (u^2)) + (((z) * (x*u)) + (((z*z) * (u^2)) + (0)))))))) - (((x*u) * (1^2)) + (((0) * (1*1)) + (((f) * (1*1)) + (((u*v) * (1*1)) + (((0) * (1^2)) + (((g) * (1*1)) + (((v*t) * (1^2)) + (0)))))))) = x^2-v*t-u*v+u^2*z^2-g-f-x*u+3*x*u*z
  ring

theorem binaryInvariantComm4_14 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 1 4 = t^2*z^2+2*v*t*z-v*t*z^2+v^2-g*z^2-f*z^2-x*u*z^2 := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1) * (v^2)) + (((0) * (0)) + (((z) * (v*t)) + (((1*z) * (0)) + (((0) * (0)) + (((z) * (v*t)) + (((z*z) * (t^2)) + (0)))))))) - (((x*u) * (z^2)) + (((0) * (0)) + (((f) * (z*z)) + (((u*v) * (0)) + (((0) * (0)) + (((g) * (z*z)) + (((v*t) * (z^2)) + (0)))))))) = t^2*z^2+2*v*t*z-v*t*z^2+v^2-g*z^2-f*z^2-x*u*z^2
  ring

theorem binaryInvariantComm4_40 (z x u v t f g : ℂ) :
    binaryInvariantComm4 z x u v t f g 4 0 = -t^2-2*u*t-u^2+u^2*z^2+2*x*u*z+x^2 := by
  simp only [binaryInvariantComm4, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1^2) * (x^2)) + (((0) * (x*u)) + (((1*z) * (x*u)) + (((0) * (x*u)) + (((0) * (u^2)) + (((1*z) * (x*u)) + (((z^2) * (u^2)) + (0)))))))) - (((u^2) * (1^2)) + (((0) * (1*1)) + (((u*t) * (1*1)) + (((0) * (1*1)) + (((0) * (1^2)) + (((u*t) * (1*1)) + (((t^2) * (1^2)) + (0)))))))) = -t^2-2*u*t-u^2+u^2*z^2+2*x*u*z+x^2
  ring

/-- All supports, including all zero patterns, are covered by the
invariant calculation. No support-by-support oracle is used. -/
theorem binary4_all_supports_invariants (z x u v t f g : ℂ) (hz : z ≠ 0)
    (hfg : f*g = x*u*v*t) (hxfg : x=0 → f=0 ∧ g=0)
    (h : ∀ i k, binaryInvariantComm4 z x u v t f g i k=0) :
    (u=x ∧ v=x*z ∧ t=x*z ∧ f=x^2*z ∧ g=x^2*z) ∨
    (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=x^2 ∧ g=0) ∨
    (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=0 ∧ g=x^2) ∨
    (x=0 ∧ u=0 ∧ v=0 ∧ t=0 ∧ f=0 ∧ g=0) := by
  apply binary4_invariant_classification z x u v t f g hz hfg hxfg
  · simpa only [binaryInvariantComm4_12] using h 1 2
  · simpa only [binaryInvariantComm4_46] using h 4 6
  · simpa only [binaryInvariantComm4_11] using h 1 1
  · simpa only [binaryInvariantComm4_42] using h 4 2
  · simpa only [binaryInvariantComm4_16] using h 1 6
  · simpa only [binaryInvariantComm4_10] using h 1 0
  · simpa only [binaryInvariantComm4_14] using h 1 4
  · simpa only [binaryInvariantComm4_40] using h 4 0

set_option maxHeartbeats 8000000 in
/-- The homogeneous invariant matrix is the actual product of the four
admissible binary faces for every pair of enumerated rows. -/
theorem binaryTransfer4_invariant (W : BinaryWeights ℂ) (i j : Fin 7) :
    binaryTransfer4 W i j =
      binaryInvariantMatrix4 ((W 0)^2) (W 1*W 2) (W 3*W 5) (W 4*W 6)
        (W 0*W 1*W 4*W 5) (W 0*W 2*W 3*W 6) i j := by
  rw [binaryTransfer4_table]
  fin_cases i <;> fin_cases j <;>
    simp [binaryTable4, binaryInvariantMatrix4]
  all_goals ring
  exact Or.inl (Or.inl True.intro)

theorem binaryRows4_valid : ∀ i : Fin 7, RowValid (binaryRows4 i) := by decide

theorem binaryRows4_injective : Function.Injective binaryRows4 := by
  unfold Function.Injective
  decide

theorem binaryRows4_cover : ∀ r : Fin 4 → Bit, RowValid r →
    ∃ i : Fin 7, binaryRows4 i = r := by decide

/-- The seven enumerated rows are exactly the rows of the general transfer
matrix, not an independently postulated state space. -/
noncomputable def rowEquiv4 : Fin 7 ≃ Row 3 :=
  Equiv.ofBijective (fun i => ⟨binaryRows4 i, binaryRows4_valid i⟩)
    ⟨fun i j h => binaryRows4_injective (congrArg Subtype.val h),
      fun r => by
        obtain ⟨i,hi⟩ := binaryRows4_cover r.val r.property
        exact ⟨i,Subtype.ext hi⟩⟩

theorem transfer_rowEquiv4 (W : BinaryWeights ℂ) (i j : Fin 7) :
    transfer W (rowEquiv4 i) (rowEquiv4 j) = binaryTransfer4 W i j := rfl

theorem binaryInvariant_pure4 (z : ℂ) (i j : Fin 7) :
    binaryTransfer4 (pureFace z 1 1 1) i j =
      binaryInvariantMatrix4 1 1 z z z z i j := by
  rw [binaryTransfer4_invariant]
  simp [pureFace]

/-- Exact commutator of the genuine length-four transfer matrix expressed in
the enumerated rows. The sum is transported by a proved equivalence. -/
theorem binaryInvariantComm4_of_commute (z : ℂ) (W : BinaryWeights ℂ)
    (h : commute (n:=3) (pureFace z 1 1 1) W) (i k : Fin 7) :
    binaryInvariantComm4 z ((W 0)^2) (W 1*W 2) (W 3*W 5) (W 4*W 6)
      (W 0*W 1*W 4*W 5) (W 0*W 2*W 3*W 6) i k = 0 := by
  classical
  have he := congrFun (congrFun h (rowEquiv4 i)) (rowEquiv4 k)
  simp only [Matrix.mul_apply] at he
  have hleft := Equiv.sum_comp rowEquiv4
    (fun j : Row 3 => transfer (pureFace z 1 1 1) (rowEquiv4 i) j *
      transfer W j (rowEquiv4 k))
  have hright := Equiv.sum_comp rowEquiv4
    (fun j : Row 3 => transfer W (rowEquiv4 i) j *
      transfer (pureFace z 1 1 1) j (rowEquiv4 k))
  rw [←hleft,←hright] at he
  simp_rw [transfer_rowEquiv4, binaryInvariant_pure4, binaryTransfer4_invariant W] at he
  exact sub_eq_zero.mpr he

theorem binary4_actual_invariants (z : ℂ) (W : BinaryWeights ℂ) (hz : z≠0)
    (h : commute (n:=3) (pureFace z 1 1 1) W) :
    let x := (W 0)^2
    let u := W 1*W 2
    let v := W 3*W 5
    let t := W 4*W 6
    let f := W 0*W 1*W 4*W 5
    let g := W 0*W 2*W 3*W 6
    (u=x ∧ v=x*z ∧ t=x*z ∧ f=x^2*z ∧ g=x^2*z) ∨
    (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=x^2 ∧ g=0) ∨
    (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=0 ∧ g=x^2) ∨
    (x=0 ∧ u=0 ∧ v=0 ∧ t=0 ∧ f=0 ∧ g=0) := by
  dsimp only
  apply binary4_all_supports_invariants _ _ _ _ _ _ _ hz
  · ring
  · intro hx
    have hw : W 0=0 := by
      rw [pow_two] at hx
      exact (mul_eq_zero.mp hx).elim id id
    simp [hw]
  · exact binaryInvariantComm4_of_commute z W h

theorem binaryInvariant_shift4 (i j : Fin 7) :
    binaryTransfer4 (shiftFace (K:=ℂ)) i j =
      binaryInvariantMatrix4 1 0 0 1 1 0 i j := by
  rw [binaryTransfer4_invariant]
  simp [shiftFace]

theorem binaryInvariant_inverse4 (i j : Fin 7) :
    binaryTransfer4 (inverseShiftFace (K:=ℂ)) i j =
      binaryInvariantMatrix4 1 0 0 1 0 1 i j := by
  rw [binaryTransfer4_invariant]
  simp [inverseShiftFace]

set_option maxHeartbeats 8000000 in
theorem binaryInvariantMatrix4_classification (z x u v t f g : ℂ)
    (h :
      (u=x ∧ v=x*z ∧ t=x*z ∧ f=x^2*z ∧ g=x^2*z) ∨
      (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=x^2 ∧ g=0) ∨
      (u=0 ∧ v=0 ∧ t^2=x^2 ∧ f=0 ∧ g=x^2) ∨
      (x=0 ∧ u=0 ∧ v=0 ∧ t=0 ∧ f=0 ∧ g=0)) :
    binaryInvariantMatrix4 x u v t f g =
      x^2 • binaryInvariantMatrix4 1 1 z z z z ∨
    binaryInvariantMatrix4 x u v t f g =
      x^2 • binaryInvariantMatrix4 1 0 0 1 1 0 ∨
    binaryInvariantMatrix4 x u v t f g =
      x^2 • binaryInvariantMatrix4 1 0 0 1 0 1 := by
  rcases h with ⟨hu,hv,ht,hf,hg⟩|⟨hu,hv,ht,hf,hg⟩|⟨hu,hv,ht,hf,hg⟩|⟨hx,hu,hv,ht,hf,hg⟩
  · left
    rw [hu,hv,ht,hf,hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [binaryInvariantMatrix4,Matrix.smul_apply,smul_eq_mul] <;> ring
  · right; left
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [binaryInvariantMatrix4,Matrix.smul_apply,smul_eq_mul,hu,hv,ht,hf,hg]
  · right; right
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [binaryInvariantMatrix4,Matrix.smul_apply,smul_eq_mul,hu,hv,ht,hf,hg]
  · left
    rw [hx,hu,hv,ht,hf,hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [binaryInvariantMatrix4,Matrix.smul_apply,smul_eq_mul]

/-- The forward implication of Proposition 4.1 for the actual length-four
matrix with canonical Q, for all W, including matrices that vanish. -/
theorem binary4_commute_classification (z : ℂ) (W : BinaryWeights ℂ) (hz : z≠0)
    (h : commute (n:=3) (pureFace z 1 1 1) W) :
    ∃ k : ℂ, transfer (n:=3) W=k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=3) W=k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=3) W=k • transfer (inverseShiftFace (K:=ℂ)) := by
  have hi := binary4_actual_invariants z W hz h
  have hm := binaryInvariantMatrix4_classification z ((W 0)^2) (W 1*W 2)
    (W 3*W 5) (W 4*W 6) (W 0*W 1*W 4*W 5) (W 0*W 2*W 3*W 6) hi
  refine ⟨((W 0)^2)^2,?_⟩
  rcases hm with hm|hm|hm
  · left
    ext i j
    obtain ⟨i,rfl⟩ := rowEquiv4.surjective i
    obtain ⟨j,rfl⟩ := rowEquiv4.surjective j
    simp only [Matrix.smul_apply,transfer_rowEquiv4,binaryTransfer4_invariant W,
      binaryInvariant_pure4]
    exact congrFun (congrFun hm i) j
  · right; left
    ext i j
    obtain ⟨i,rfl⟩ := rowEquiv4.surjective i
    obtain ⟨j,rfl⟩ := rowEquiv4.surjective j
    simp only [Matrix.smul_apply,transfer_rowEquiv4,binaryTransfer4_invariant W,
      binaryInvariant_shift4]
    exact congrFun (congrFun hm i) j
  · right; right
    ext i j
    obtain ⟨i,rfl⟩ := rowEquiv4.surjective i
    obtain ⟨j,rfl⟩ := rowEquiv4.surjective j
    simp only [Matrix.smul_apply,transfer_rowEquiv4,binaryTransfer4_invariant W,
      binaryInvariant_inverse4]
    exact congrFun (congrFun hm i) j

end Paper.Transfer
