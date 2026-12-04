import Paper.Sections.InversionMatrices

namespace Paper.InversionA4

open Paper.FaceEquation Paper.Support Paper.InversionDegeneracy Paper.InversionGroup

/-- Each parity type is inverted in its own admissible occupation blocks. -/
def invertBC {K : Type*} [Field K] (w : Types K) : Types K :=
  fun t => inverseBC (w t)

def invertAD {K : Type*} [Field K] (w : Types K) : Types K :=
  fun t => inverseAD (w t)

theorem lift_BC {K : Type*} [Zero K] (w : Types K) (t a b c d : Bit) :
    lift w (t,a) (1-t,b) (1-t,c) (t,d) = binary (w t) a b c d := by
  simp [lift]

theorem lift_AD {K : Type*} [Zero K] (w : Types K) (t a b c d : Bit) :
    lift w (t,a) (1-t,b) (1-t,c) (t,d) = binary (w t) a b c d :=
  lift_BC w t a b c d

def liftedBCMatrix {K : Type*} [Zero K] (w : Types K) (t : Bit) : Matrix Bit Bit K :=
  fun b c => lift w (t,0) (1-t,b) (1-t,c) (t,0)

def liftedADMatrix {K : Type*} [Zero K] (w : Types K) (t : Bit) : Matrix Bit Bit K :=
  fun a d => lift w (t,a) (1-t,0) (1-t,0) (t,d)

theorem liftedBC_eq {K : Type*} [Zero K] (w : Types K) (t : Bit) :
    liftedBCMatrix w t = blockBC (w t) := by
  ext b c
  exact lift_BC w t 0 b c 0

theorem liftedAD_eq {K : Type*} [Zero K] (w : Types K) (t : Bit) :
    liftedADMatrix w t = blockAD (w t) := by
  ext a d
  exact lift_AD w t a 0 0 d

/-- Inversion is matrix multiplication, not the pointwise product of functions. -/
theorem lifted_blocks_BC {K : Type*} [Field K] (w : Types K) (t : Bit)
    (hd : delta1 (w t) ≠ 0) :
    liftedBCMatrix (invertBC w) t * liftedBCMatrix w t = 1 := by
  rw [liftedBC_eq,liftedBC_eq]
  exact (inverseBC_block (w t) hd).1

theorem lifted_blocks_AD {K : Type*} [Field K] (w : Types K) (t : Bit)
    (hd : delta2 (w t) ≠ 0) :
    liftedADMatrix (invertAD w) t * liftedADMatrix w t = 1 := by
  rw [liftedAD_eq,liftedAD_eq]
  exact (inverseAD_block (w t) hd).1

theorem type_coordinates_BC {K : Type*} [Field K] (w : Types K) (t : Bit)
    (hw : FullSupport (w t)) (hd : delta1 (w t) ≠ 0) :
    coordinates (invertBC w t) = I1 (coordinates (w t)) :=
  inverseBC_coordinates (w t) hw hd

theorem type_coordinates_AD {K : Type*} [Field K] (w : Types K) (t : Bit)
    (hw : FullSupport (w t)) (hd : delta2 (w t) ≠ 0) :
    coordinates (invertAD w t) = I2 (coordinates (w t)) :=
  inverseAD_coordinates (w t) hw hd

/-- Sublattice activity differs from the product of the four factors
    of a single face type. This is the activity a_π of Remark B.3. -/
def subActivity {K : Type*} [Field K] (p q : BinaryWeights K) : K :=
  p 5 * p 1 * q 3 * q 2 / (p 0 * q 0)^2

theorem subActivity_ne_zero {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : FullSupport p) (hq : FullSupport q) : subActivity p q ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hp 5) (hp 1)) (hq 3)) (hq 2))
    (pow_ne_zero 2 (mul_ne_zero (hp 0) (hq 0)))

set_option maxHeartbeats 2000000 in
theorem subActivity_BC {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : FullSupport p) (hq : FullSupport q)
    (hdp : delta1 p ≠ 0) (hdq : delta1 q ≠ 0) :
    subActivity (inverseBC p) (inverseBC q) =
      (1 - 1 / coordY p)^2 * (1 / coordY q)^2 / subActivity p q := by
  have hdp' : p 0 * p 4 - p 2 * p 3 ≠ 0 := hdp
  have hdq' : q 0 * q 4 - q 2 * q 3 ≠ 0 := hdq
  have hdq'' : q 0 * q 4 - q 3 * q 2 ≠ 0 := by
    rw [mul_comm (q 3) (q 2)]
    exact hdq'
  simp [subActivity, inverseBC, coordY, delta1]
  field_simp [hp 0, hp 1, hp 2, hp 3, hp 4, hp 5,
    hq 0, hq 2, hq 3, hq 4, hdp', hdq', hdq'']

set_option maxHeartbeats 2000000 in
theorem subActivity_AD {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : FullSupport p) (hq : FullSupport q)
    (hdp : delta2 p ≠ 0) (hdq : delta2 q ≠ 0) :
    subActivity (inverseAD p) (inverseAD q) =
      (1 - 1 / coordX q)^2 * (1 / coordX p)^2 / subActivity p q := by
  have hdp' : p 0 * p 6 - p 1 * p 5 ≠ 0 := hdp
  have hdq' : q 0 * q 6 - q 1 * q 5 ≠ 0 := hdq
  have hdp'' : p 0 * p 6 - p 5 * p 1 ≠ 0 := by
    rw [mul_comm (p 5) (p 1)]
    exact hdp'
  rw [inverseAD_entries, inverseAD_entries]
  simp [subActivity, coordX, delta2]
  field_simp [hp 0, hp 1, hp 5, hp 6, hq 0, hq 1, hq 2, hq 3, hq 5, hq 6, hdp', hdq', hdp'']

/-- One sublattice activity together with its own and the other parity's
    reduced coordinates. Exchanging the types gives the other activity. -/
structure S (K : Type*) where
  a : K
  x : K
  y : K
  u : K
  v : K
deriving DecidableEq

def state {K : Type*} [Field K] (p q : BinaryWeights K) : S K :=
  ⟨subActivity p q, 1 / coordX p, 1 / coordY p, 1 / coordX q, 1 / coordY q⟩

def J1 {K : Type*} [Field K] (s : S K) : S K :=
  ⟨(1-s.y)^2 * s.v^2 / s.a, (1-s.y)/s.x, s.y, (1-s.v)/s.u, s.v⟩

def J2 {K : Type*} [Field K] (s : S K) : S K :=
  ⟨(1-s.u)^2 * s.x^2 / s.a, s.x, (1-s.x)/s.y, s.u, (1-s.u)/s.v⟩

def J {K : Type*} [Field K] (s : S K) : S K := J2 (J1 s)

theorem state_BC {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : FullSupport p) (hq : FullSupport q)
    (hdp : delta1 p ≠ 0) (hdq : delta1 q ≠ 0) :
    state (inverseBC p) (inverseBC q) = J1 (state p q) := by
  have hP := inverseBC_coordinates p hp hdp
  have hQ := inverseBC_coordinates q hq hdq
  have hx := congrArg (fun s : State K => s.2.1) hP
  have hy := congrArg (fun s : State K => s.2.2) hP
  have hu := congrArg (fun s : State K => s.2.1) hQ
  have hv := congrArg (fun s : State K => s.2.2) hQ
  change 1 / coordX (inverseBC p) = (1 - 1 / coordY p) / (1 / coordX p) at hx
  change 1 / coordY (inverseBC p) = 1 / coordY p at hy
  change 1 / coordX (inverseBC q) = (1 - 1 / coordY q) / (1 / coordX q) at hu
  change 1 / coordY (inverseBC q) = 1 / coordY q at hv
  unfold state J1
  rw [subActivity_BC p q hp hq hdp hdq, hx, hy, hu, hv]

theorem state_AD {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : FullSupport p) (hq : FullSupport q)
    (hdp : delta2 p ≠ 0) (hdq : delta2 q ≠ 0) :
    state (inverseAD p) (inverseAD q) = J2 (state p q) := by
  have hP := inverseAD_coordinates p hp hdp
  have hQ := inverseAD_coordinates q hq hdq
  have hx := congrArg (fun s : State K => s.2.1) hP
  have hy := congrArg (fun s : State K => s.2.2) hP
  have hu := congrArg (fun s : State K => s.2.1) hQ
  have hv := congrArg (fun s : State K => s.2.2) hQ
  change 1 / coordX (inverseAD p) = 1 / coordX p at hx
  change 1 / coordY (inverseAD p) = (1 - 1 / coordX p) / (1 / coordY p) at hy
  change 1 / coordX (inverseAD q) = 1 / coordX q at hu
  change 1 / coordY (inverseAD q) = (1 - 1 / coordX q) / (1 / coordY q) at hv
  unfold state J2
  rw [subActivity_AD p q hp hq hdp hdq, hx, hy, hu, hv]

end Paper.InversionA4
