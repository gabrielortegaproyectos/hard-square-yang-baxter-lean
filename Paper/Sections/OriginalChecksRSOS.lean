import Paper.Sections.OriginalChecksExact
import Paper.Sections.HeightTwoLifts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Paper.OriginalChecks

open Paper.FaceEquation

/-- The seven transported critical A4 RSOS weights, in the paper's face
ordering. Parameter t is the positive inverse square root of the golden ratio.
The two spectral coordinates are x = sin(λ-u), y = sin u. -/
def rsosFace {K : Type*} [CommRing K] (t x y : K) : BinaryWeights K :=
  fun j => match j.val with
  | 0 => x+y
  | 1 => x
  | 2 => t*y
  | 3 => t*y
  | 4 => x+t^2*y
  | 5 => x
  | _ => x+(1+t^2)*y

def rsosMiddleX {K : Type*} [CommRing K] (x y u v : K) : K := x*u-y*v
def rsosMiddleY {K : Type*} [CommRing K] (t x y u v : K) : K :=
  x*v+y*u+(1+t^2)*y*v

set_option maxHeartbeats 15000000 in
/-- Coefficientwise exact Yang–Baxter identity. All 64 boundary residuals
are either zero identically, or one of ±C, ±t C times t^4+t^2-1.
No numerical approximations or division are needed. -/
theorem rsos_binary_fyb {K : Type*} [CommRing K] (t x y u v : K)
    (ht : t^4+t^2-1=0) :
    FYB (binary (rsosFace t x y))
      (binary (rsosFace t (rsosMiddleX x y u v) (rsosMiddleY t x y u v)))
      (binary (rsosFace t u v)) 1 := by
  intro a b c d e f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f
  all_goals simp [Fin.sum_univ_two,binary,faceIndex,rsosFace,rsosMiddleX,rsosMiddleY]
  all_goals
    first
    | linear_combination (0:K)*ht
    | linear_combination (t^2*y^2*v^2+y^2*v^2+x*y*v^2+y^2*u*v)*ht
    | linear_combination -(t^2*y^2*v^2+y^2*v^2+x*y*v^2+y^2*u*v)*ht
    | linear_combination t*(t^2*y^2*v^2+y^2*v^2+x*y*v^2+y^2*u*v)*ht
    | linear_combination -t*(t^2*y^2*v^2+y^2*v^2+x*y*v^2+y^2*u*v)*ht

theorem rsos_binary_scale {K : Type*} [CommRing K] (t s x y : K) (a b c d : Bit) :
    binary (rsosFace t (s*x) (s*y)) a b c d =
      s * binary (rsosFace t x y) a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [binary,faceIndex,rsosFace] <;> ring

noncomputable def rsosT : ℝ := Real.sqrt ((Real.sqrt 5-1)/2)
noncomputable def rsosSin : ℝ := Real.sin (Real.pi/5)
noncomputable def rsosX (u : ℝ) : ℝ := Real.sin (Real.pi/5-u)
noncomputable def rsosY (u : ℝ) : ℝ := Real.sin u

private theorem rsosRad_pos : 0 < (Real.sqrt 5-1)/2 := by
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ)),Real.sqrt_nonneg 5]

theorem rsosT_pos : 0 < rsosT := Real.sqrt_pos.2 rsosRad_pos

theorem rsosT_sq : rsosT^2 = (Real.sqrt 5-1)/2 := by
  unfold rsosT
  exact Real.sq_sqrt (le_of_lt rsosRad_pos)

theorem rsosT_relation : rsosT^4+rsosT^2-1=0 := by
  rw [show rsosT^4=(rsosT^2)^2 by ring,rsosT_sq]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]

theorem rsosT_cos : 1+rsosT^2=2*Real.cos (Real.pi/5) := by
  rw [rsosT_sq,Real.cos_pi_div_five]
  ring

theorem rsosSin_pos : 0 < rsosSin := by
  unfold rsosSin
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- The exact addition law for the normalized spectral coordinates.
Both middle coordinates have the same extra factor sin λ. -/
theorem rsosTrig_middleX (u v : ℝ) :
    rsosMiddleX (rsosX u) (rsosY u) (rsosX v) (rsosY v) =
      rsosSin*rsosX (u+v) := by
  simp only [rsosMiddleX,rsosX,rsosY,rsosSin,Real.sin_sub,Real.sin_add,Real.cos_add]
  linear_combination (Real.sin u * Real.sin v) * (Real.sin_sq_add_cos_sq (Real.pi/5))

theorem rsosTrig_middleY (u v : ℝ) :
    rsosMiddleY rsosT (rsosX u) (rsosY u) (rsosX v) (rsosY v) =
      rsosSin*rsosY (u+v) := by
  simp only [rsosMiddleY,rsosX,rsosY,rsosSin,Real.sin_sub,Real.sin_add,rsosT_cos]
  ring

noncomputable def rsosTypes (u : ℝ) : Types ℝ :=
  fun _ => rsosFace rsosT (rsosX u) (rsosY u)

theorem rsosTrig_fyb (u v : ℝ) :
    FYB (binary (rsosTypes u 0)) (binary (rsosTypes (u+v) 0))
      (binary (rsosTypes v 0)) 1 := by
  have he := rsos_binary_fyb rsosT (rsosX u) (rsosY u) (rsosX v) (rsosY v) rsosT_relation
  rw [rsosTrig_middleX,rsosTrig_middleY] at he
  intro a b c d e f
  have hb := he a b c d e f
  simp only [Fin.sum_univ_two,rsos_binary_scale,one_mul] at hb
  simp only [rsosTypes,Fin.sum_univ_two,one_mul]
  apply (mul_left_cancel₀ (ne_of_gt rsosSin_pos))
  linear_combination hb

theorem rsos_staggered_fyb (u v : ℝ) :
    staggered (rsosTypes u) (rsosTypes (u+v)) (rsosTypes v) (fun _ => 1) := by
  intro t a b c d e f
  exact rsosTrig_fyb u v a b c d e f

theorem rsos_height_fyb (u v : ℝ) :
    FYB (lift (rsosTypes u)) (lift (rsosTypes (u+v))) (lift (rsosTypes v)) 1 :=
  (staggered_from_fyb_iff _ _ _ _).mpr (rsos_staggered_fyb u v)

/-- In the parity/occupation presentation, heights 1 and 4 are occupied
and have sin(h λ)=sin λ; heights 2 and 3 have sin(h λ)=sin(2λ).
The two equalities within the reflected pairs are recorded separately. -/
theorem rsos_reflected_sines :
    Real.sin (3*Real.pi/5)=Real.sin (2*(Real.pi/5)) ∧
      Real.sin (4*Real.pi/5)=rsosSin := by
  constructor
  · rw [show 3*Real.pi/5=Real.pi-2*(Real.pi/5) by ring,Real.sin_pi_sub]
  · unfold rsosSin
    rw [show 4*Real.pi/5=Real.pi-Real.pi/5 by ring,Real.sin_pi_sub]

noncomputable def rsosHeightSin (h : Bit × Bit) : ℝ :=
  if h.2=1 then rsosSin else Real.sin (2*(Real.pi/5))

/-- The original sine/square-root formula, on the actual A4 path in
parity/occupation coordinates, with zero weight off admissible faces. -/
noncomputable def rsosRaw (u : ℝ) (a b c d : Bit × Bit) : ℝ := by
  classical
  exact if Paper.Height.a4Edge a b ∧ Paper.Height.a4Edge c d ∧
      Paper.Height.a4Edge a c ∧ Paper.Height.a4Edge b d then
    (if b=c then rsosX u else 0) +
    (if a=d then rsosY u * (Real.sqrt (rsosHeightSin b * rsosHeightSin c) /
      rsosHeightSin a) else 0)
  else 0

private theorem rsosSqrt_eq_of_sq_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : y^2=x) : Real.sqrt x=y := by
  have hs := Real.sq_sqrt hx
  have hnn := Real.sqrt_nonneg x
  have hf : (Real.sqrt x-y)*(Real.sqrt x+y)=0 := by linear_combination hs-he
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  · linarith

set_option maxHeartbeats 15000000 in
/-- Exact equality of the raw square-root formula and the seven-weight
transport, for both types and for every real spectral parameter. -/
theorem rsos_raw_transport (u : ℝ) :
    rsosRaw u = lift (rsosTypes u) := by
  let p : ℝ := 1+rsosT^2
  let s : ℝ := rsosSin
  have hs : 0<s := rsosSin_pos
  have hp : 0<p := by dsimp [p]; positivity
  have ht : 0<rsosT := rsosT_pos
  have hprod : rsosT^2*p=1 := by
    dsimp [p]
    linear_combination rsosT_relation
  have hd : Real.sin (2*(Real.pi/5))=p*s := by
    rw [Real.sin_two_mul]
    change 2*Real.sin (Real.pi/5)*Real.cos (Real.pi/5) =
      (1+rsosT^2)*Real.sin (Real.pi/5)
    rw [rsosT_cos]
    ring
  have hroo : Real.sqrt (s*s)=s :=
    rsosSqrt_eq_of_sq_nonneg _ _ (by positivity) hs.le (by ring)
  have hree : Real.sqrt ((p*s)*(p*s))=p*s :=
    rsosSqrt_eq_of_sq_nonneg _ _ (by positivity) (by positivity) (by ring)
  have hrmix : Real.sqrt ((p*s)*s)=rsosT*p*s := by
    apply rsosSqrt_eq_of_sq_nonneg _ _ (by positivity) (by positivity)
    calc
      (rsosT*p*s)^2 = (rsosT^2*p)*p*s^2 := by ring
      _ = (p*s)*s := by rw [hprod]; ring
  have hrmix' : Real.sqrt (s*(p*s))=rsosT*p*s := by rw [mul_comm,hrmix]
  have hoo : Real.sqrt (s*s)/(p*s)=rsosT^2 := by
    rw [hroo]
    apply (div_eq_iff (mul_ne_zero hp.ne' hs.ne')).2
    calc
      s = (rsosT^2*p)*s := by rw [hprod,one_mul]
      _ = rsosT^2*(p*s) := by ring
  have hee : Real.sqrt ((p*s)*(p*s))/(p*s)=1 := by
    rw [hree]
    exact div_self (mul_ne_zero hp.ne' hs.ne')
  have heo : Real.sqrt ((p*s)*(p*s))/s=p := by
    rw [hree]
    exact (div_eq_iff hs.ne').2 rfl
  have hmix : Real.sqrt ((p*s)*s)/(p*s)=rsosT := by
    rw [hrmix]
    apply (div_eq_iff (mul_ne_zero hp.ne' hs.ne')).2
    ring
  have hmix' : Real.sqrt (s*(p*s))/(p*s)=rsosT := by rw [hrmix']; exact (div_eq_iff (mul_ne_zero hp.ne' hs.ne')).2 (by ring)
  have hpdef : p=1+rsosT^2 := rfl
  funext a b c d
  rcases a with ⟨pa,oa⟩
  rcases b with ⟨pb,ob⟩
  rcases c with ⟨pc,oc⟩
  rcases d with ⟨pd,od⟩
  fin_cases pa <;> fin_cases pb <;> fin_cases pc <;> fin_cases pd <;>
    fin_cases oa <;> fin_cases ob <;> fin_cases oc <;> fin_cases od
  all_goals simp [rsosRaw,Paper.Height.a4Edge,lift,rsosTypes,binary,faceIndex,rsosFace,
    rsosHeightSin,hd,show rsosSin=s from rfl]
  all_goals try rw [hoo]
  all_goals try rw [hee]
  all_goals try rw [heo]
  all_goals try rw [hmix]
  all_goals try rw [hmix']
  all_goals try rw [hpdef]
  all_goals ring

theorem rsos_raw_fyb (u v : ℝ) :
    FYB (rsosRaw u) (rsosRaw (u+v)) (rsosRaw v) 1 := by
  rw [rsos_raw_transport,rsos_raw_transport,rsos_raw_transport]
  exact rsos_height_fyb u v

/-- The actual transported weights at the critical hard-hexagon specialization.
This verifies the nonzero normalization, the forbidden face and the two
invariants used in the original exact calibration. -/
theorem rsos_critical_specialization :
    let w := rsosTypes (-(Real.pi/5)) 0
    w 0 ≠ 0 ∧ w 6 = 0 ∧ w 4 * w 0 = w 3 * w 2 ∧
      w 5 * w 3 * w 2 * w 1 / (w 0)^4 = (11+5*Real.sqrt 5)/2 := by
  let t := rsosT
  let p : ℝ := 1+t^2
  let s := rsosSin
  have ht : 0<t := rsosT_pos
  have hs : 0<s := rsosSin_pos
  have hprod : t^2*p=1 := by
    dsimp [p,t]
    linear_combination rsosT_relation
  have hphi : p^2=p+1 := by
    dsimp [p,t]
    linear_combination rsosT_relation
  have hcritX : rsosX (-(Real.pi/5)) = p*s := by
    unfold rsosX
    rw [show Real.pi/5 - -(Real.pi/5) = 2*(Real.pi/5) by ring, Real.sin_two_mul]
    change 2*Real.sin (Real.pi/5)*Real.cos (Real.pi/5) =
      (1+rsosT^2)*Real.sin (Real.pi/5)
    rw [rsosT_cos]
    ring
  have hcritY : rsosY (-(Real.pi/5)) = -s := by
    unfold rsosY
    rw [Real.sin_neg]
    rfl
  dsimp only [rsosTypes]
  rw [hcritX,hcritY]
  change (p*s + -s) ≠ 0 ∧ (p*s+(1+t^2)*(-s))=0 ∧
    (p*s+t^2*(-s))*(p*s + -s)=(t*(-s))*(t*(-s)) ∧
      (p*s)*(t*(-s))*(t*(-s))*(p*s)/(p*s + -s)^4=(11+5*Real.sqrt 5)/2
  have h0 : p*s + -s=t^2*s := by dsimp [p]; ring
  have h4 : p*s+t^2*(-s)=s := by dsimp [p]; ring
  rw [h0,h4]
  refine ⟨mul_ne_zero (pow_ne_zero _ ht.ne') hs.ne',?_,by ring,?_⟩
  · dsimp [p]
    ring
  · have hpow : (t^2)^4*p^4=1 := by
      calc
        (t^2)^4*p^4=(t^2*p)^4 := by ring
        _=1 := by rw [hprod,one_pow]
    have hpform : p=(1+Real.sqrt 5)/2 := by
      dsimp [p,t]
      rw [rsosT_sq]
      ring
    have hp5 : p^5=(11+5*Real.sqrt 5)/2 := by
      have h3 : p^3=2*p+1 := by linear_combination (p+1)*hphi
      have h4' : p^4=3*p+2 := by linear_combination p*h3+2*hphi
      have h5 : p^5=5*p+3 := by linear_combination p*h4'+3*hphi
      rw [h5,hpform]
      ring
    rw [←hp5]
    apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ht.ne') hs.ne'))).2
    calc
      (p*s)*(t*(-s))*(t*(-s))*(p*s) = (t^2*p)*p*s^4 := by ring
      _ = p*s^4 := by rw [hprod,one_mul]
      _ = ((t^2)^4*p^4)*p*s^4 := by rw [hpow,one_mul]
      _ = p^5*(t^2*s)^4 := by ring

end Paper.OriginalChecks
