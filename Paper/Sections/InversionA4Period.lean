import Paper.Sections.InversionA4

namespace Paper.InversionA4

open Paper.InversionGroup

/-- A nonsingular Lyness cycle with its wraparound equations. -/
structure Cycle (K : Type*) [Field K] where
  x : K
  y : K
  c : K
  d : K
  e : K
  hx : x ≠ 0
  hy : y ≠ 0
  hc : c ≠ 0
  hd : d ≠ 0
  he : e ≠ 0
  rc : (1-y)/x = c
  rd : (1-c)/y = d
  re : (1-d)/c = e
  rx : (1-e)/d = x
  ry : (1-x)/e = y

def cycle {K : Type*} [Field K] (x y : K)
    (h : Regular ((1:K),x,y)) : Cycle K where
  x := x
  y := y
  c := (1-y)/x
  d := (x+y-1)/(x*y)
  e := (1-x)/y
  hx := h.2.1
  hy := h.2.2.1
  hc := div_ne_zero (sub_ne_zero.mpr (Ne.symm h.2.2.2.2.1)) h.2.1
  hd := div_ne_zero (sub_ne_zero.mpr h.2.2.2.2.2) (mul_ne_zero h.2.1 h.2.2.1)
  he := div_ne_zero (sub_ne_zero.mpr (Ne.symm h.2.2.2.1)) h.2.2.1
  rc := rfl
  rd := (lyness_cycle x y h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).1
  re := (lyness_cycle x y h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.1
  rx := (lyness_cycle x y h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.2.1
  ry := (lyness_cycle x y h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.2.2

def Cycle.prod {K : Type*} [Field K] (p : Cycle K) : K :=
  p.x*p.y*p.c*p.d*p.e

theorem Cycle.prod_ne_zero {K : Type*} [Field K] (p : Cycle K) :
    p.prod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero p.hx p.hy) p.hc) p.hd) p.he

theorem Cycle.one_y {K : Type*} [Field K] (p : Cycle K) : 1-p.y=p.c*p.x :=
  (div_eq_iff p.hx).mp p.rc

theorem Cycle.one_c {K : Type*} [Field K] (p : Cycle K) : 1-p.c=p.d*p.y :=
  (div_eq_iff p.hy).mp p.rd

theorem Cycle.one_d {K : Type*} [Field K] (p : Cycle K) : 1-p.d=p.e*p.c :=
  (div_eq_iff p.hc).mp p.re

theorem Cycle.one_e {K : Type*} [Field K] (p : Cycle K) : 1-p.e=p.x*p.d :=
  (div_eq_iff p.hd).mp p.rx

theorem Cycle.one_x {K : Type*} [Field K] (p : Cycle K) : 1-p.x=p.y*p.e :=
  (div_eq_iff p.he).mp p.ry

/-- The product of the five complementary terms equals Pi squared. -/
theorem complement_product {K : Type*} [Field K] (p : Cycle K) :
    (1-p.x)*(1-p.y)*(1-p.c)*(1-p.d)*(1-p.e)=p.prod^2 := by
  rw [p.one_x,p.one_y,p.one_c,p.one_d,p.one_e]
  unfold Cycle.prod
  ring

def Pi {K : Type*} [Field K] (x y : K) : K :=
  (1-x)*(1-y)*(x+y-1)/(x*y)

theorem cycle_product {K : Type*} [Field K] (x y : K)
    (h : Regular ((1:K),x,y)) : (cycle x y h).prod = Pi x y := by
  have hx := h.2.1
  have hy := h.2.2.1
  change x*y*((1-y)/x)*((x+y-1)/(x*y))*((1-x)/y) = Pi x y
  unfold Pi
  field_simp [hx,hy]

def stepA {K : Type*} [Field K] (a c C y v : K) : K :=
  (1-C)^2*c^2 / ((1-y)^2*v^2/a)

theorem J_step {K : Type*} [Field K] {a x y u v c d C D : K}
    (hc : (1-y)/x=c) (hd : (1-c)/y=d)
    (hC : (1-v)/u=C) (hD : (1-C)/v=D) :
    J (⟨a,x,y,u,v⟩ : S K) = ⟨stepA a c C y v,c,d,C,D⟩ := by
  change (⟨(1-(1-v)/u)^2*((1-y)/x)^2/((1-y)^2*v^2/a),
    (1-y)/x,(1-(1-y)/x)/y,(1-v)/u,(1-(1-v)/u)/v⟩ : S K) =
      ⟨stepA a c C y v,c,d,C,D⟩
  rw [hc,hC,hd,hD]; rfl

def J5 {K : Type*} [Field K] (s : S K) : S K := J (J (J (J (J s))))

set_option maxHeartbeats 3000000 in
theorem return_cycle {K : Type*} [Field K] (p q : Cycle K) (a : K)
    (ha : a ≠ 0) :
    J5 (⟨a,p.x,p.y,q.x,q.y⟩ : S K) =
      ⟨(q.prod/p.prod)^2*a,p.x,p.y,q.x,q.y⟩ := by
  unfold J5
  rw [J_step p.rc p.rd q.rc q.rd, J_step p.re p.rx q.re q.rx,
    J_step p.ry p.rc q.ry q.rc, J_step p.rd p.re q.rd q.re,
    J_step p.rx p.ry q.rx q.ry]
  congr 1
  unfold stepA Cycle.prod
  rw [p.one_y,p.one_d,p.one_x,p.one_c,p.one_e,
    q.one_c,q.one_e,q.one_y,q.one_d,q.one_x]
  field_simp [ha,p.hx,p.hy,p.hc,p.hd,p.he,q.hx,q.hy,q.hc,q.hd,q.he]

/-- The return map fixes both Lyness pairs and rescales the first activity
    by (Pi_other/Pi_own)^2. The second activity is obtained by swapping types. -/
theorem return_formula {K : Type*} [Field K] (a x y u v : K)
    (ha : a ≠ 0) (hp : Regular ((1:K),x,y)) (hq : Regular ((1:K),u,v)) :
    J5 (⟨a,x,y,u,v⟩ : S K) =
      ⟨(Pi u v/Pi x y)^2*a,x,y,u,v⟩ := by
  have h := return_cycle (cycle x y hp) (cycle u v hq) a ha
  rw [cycle_product,cycle_product] at h
  exact h

theorem Pi_ne_zero {K : Type*} [Field K] (x y : K) (h : Regular ((1:K),x,y)) :
    Pi x y ≠ 0 := by
  rw [← cycle_product x y h]
  exact (cycle x y h).prod_ne_zero

theorem return_reciprocal {K : Type*} [Field K] (a b x y u v : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hp : Regular ((1:K),x,y)) (hq : Regular ((1:K),u,v)) :
    let mu := (Pi u v/Pi x y)^2
    J5 (⟨a,x,y,u,v⟩ : S K) = ⟨mu*a,x,y,u,v⟩ ∧
      J5 (⟨b,u,v,x,y⟩ : S K) = ⟨mu⁻¹*b,u,v,x,y⟩ := by
  dsimp
  refine ⟨return_formula a x y u v ha hp hq,?_⟩
  rw [return_formula b u v x y hb hq hp]
  congr 1
  have hP := Pi_ne_zero x y hp
  have hQ := Pi_ne_zero u v hq
  field_simp [hP,hQ]

theorem return_unstaggered {K : Type*} [Field K] (a x y : K)
    (ha : a ≠ 0) (hp : Regular ((1:K),x,y)) :
    J5 (⟨a,x,y,x,y⟩ : S K) = ⟨a,x,y,x,y⟩ := by
  rw [return_formula a x y x y ha hp hp]
  simp [Pi_ne_zero x y hp]

/-- A rational example with a strictly growing orbit of the return map. -/
def exampleOrbit : ℕ → S ℚ
  | 0 => ⟨1,2,3,2,4⟩
  | n+1 => J5 (exampleOrbit n)

def exampleMu : ℚ := (Pi 2 4/Pi 2 3)^2

theorem exampleMu_gt_one : 1 < exampleMu := by
  norm_num [exampleMu,Pi]

theorem exampleOrbit_formula (n : ℕ) :
    exampleOrbit n = ⟨exampleMu^n,2,3,2,4⟩ := by
  induction n with
  | zero => simp [exampleOrbit]
  | succ n ih =>
    rw [exampleOrbit,ih]
    have hm : exampleMu ≠ 0 := ne_of_gt (lt_trans zero_lt_one exampleMu_gt_one)
    rw [return_formula (exampleMu^n) 2 3 2 4 (pow_ne_zero n hm)
      (by norm_num [Regular]) (by norm_num [Regular])]
    change (⟨exampleMu*exampleMu^n,2,3,2,4⟩ : S ℚ) =
      ⟨exampleMu^(n+1),2,3,2,4⟩
    rw [pow_succ']

theorem exampleOrbit_injective : Function.Injective exampleOrbit := by
  have hs : StrictMono (fun n => (exampleOrbit n).a) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [exampleOrbit_formula,exampleOrbit_formula]
    change exampleMu^n < exampleMu^(n+1)
    rw [pow_succ]
    have hp : 0 < exampleMu^n := pow_pos (lt_trans zero_lt_one exampleMu_gt_one) _
    simpa only [mul_one] using mul_lt_mul_of_pos_left exampleMu_gt_one hp
  intro n m h
  exact hs.injective (congrArg S.a h)

end Paper.InversionA4
