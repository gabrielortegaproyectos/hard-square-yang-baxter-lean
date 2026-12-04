import Paper.Sections.InversionA4Period

namespace Paper.InversionA4

open Paper.FaceEquation Paper.Support Paper.InversionDegeneracy Paper.InversionGroup

def Good {K : Type*} [Field K] (w : BinaryWeights K) : Prop :=
  FullSupport w ∧ Regular (coordinates w)

theorem good_delta1 {K : Type*} [Field K] (w : BinaryWeights K)
    (h : Good w) : delta1 w ≠ 0 := by
  intro hd
  have hy := (delta1_iff_Y w (mul_ne_zero (h.1 2) (h.1 3))).1 hd
  have hn : 1 / coordY w ≠ 1 := h.2.2.2.2.2.1
  apply hn
  rw [hy, div_one]

theorem good_delta2 {K : Type*} [Field K] (w : BinaryWeights K)
    (h : Good w) : delta2 w ≠ 0 := by
  intro hd
  have hx := (delta2_iff_X w (mul_ne_zero (h.1 1) (h.1 5))).1 hd
  have hn : 1 / coordX w ≠ 1 := h.2.2.2.2.1
  apply hn
  rw [hx, div_one]

theorem good_BC {K : Type*} [Field K] (w : BinaryWeights K) (h : Good w) :
    Good (inverseBC w) := by
  have hd := good_delta1 w h
  refine ⟨inverseBC_full w h.1 hd,?_⟩
  rw [inverseBC_coordinates w h.1 hd]
  exact I1_regular _ h.2

theorem good_AD {K : Type*} [Field K] (w : BinaryWeights K) (h : Good w) :
    Good (inverseAD w) := by
  have hd := good_delta2 w h
  refine ⟨inverseAD_full w h.1 hd,?_⟩
  rw [inverseAD_coordinates w h.1 hd]
  exact I2_regular _ h.2

def doubleFace {K : Type*} [Field K] (w : BinaryWeights K) : BinaryWeights K :=
  inverseAD (inverseBC w)

theorem good_double {K : Type*} [Field K] (w : BinaryWeights K) (h : Good w) :
    Good (doubleFace w) := good_AD _ (good_BC w h)

theorem state_double {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : Good p) (hq : Good q) :
    state (doubleFace p) (doubleFace q) = J (state p q) := by
  have hP := good_BC p hp
  have hQ := good_BC q hq
  unfold doubleFace J
  rw [state_AD _ _ hP.1 hQ.1 (good_delta2 _ hP) (good_delta2 _ hQ),
    state_BC p q hp.1 hq.1 (good_delta1 p hp) (good_delta1 q hq)]

def iterateFace {K : Type*} [Field K] : ℕ → BinaryWeights K → BinaryWeights K
  | 0,w => w
  | n+1,w => doubleFace (iterateFace n w)

def iterateState {K : Type*} [Field K] : ℕ → S K → S K
  | 0,s => s
  | n+1,s => J (iterateState n s)

theorem good_iterate {K : Type*} [Field K] (n : ℕ) (w : BinaryWeights K)
    (h : Good w) : Good (iterateFace n w) := by
  induction n with
  | zero => exact h
  | succ n ih => exact good_double _ ih

theorem state_iterate {K : Type*} [Field K] (n : ℕ) (p q : BinaryWeights K)
    (hp : Good p) (hq : Good q) :
    state (iterateFace n p) (iterateFace n q) = iterateState n (state p q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change state (doubleFace (iterateFace n p)) (doubleFace (iterateFace n q)) =
      J (iterateState n (state p q))
    rw [state_double _ _
      (good_iterate n p hp) (good_iterate n q hq), ih]

theorem state_return {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : Good p) (hq : Good q) :
    state (iterateFace 5 p) (iterateFace 5 q) =
      ⟨(Pi (1/coordX q) (1/coordY q) / Pi (1/coordX p) (1/coordY p))^2 *
        subActivity p q, 1/coordX p,1/coordY p,1/coordX q,1/coordY q⟩ := by
  rw [state_iterate 5 p q hp hq]
  change J5 (state p q) = _
  have hP : Regular ((1:K),1/coordX p,1/coordY p) :=
    ⟨one_ne_zero,hp.2.2⟩
  have hQ : Regular ((1:K),1/coordX q,1/coordY q) :=
    ⟨one_ne_zero,hq.2.2⟩
  exact return_formula _ _ _ _ _ (subActivity_ne_zero p q hp.1 hq.1) hP hQ

/-- Simultaneous return of both sublattice activities in actual face weights. -/
theorem actual_reciprocal {K : Type*} [Field K] (p q : BinaryWeights K)
    (hp : Good p) (hq : Good q) :
    let mu := (Pi (1/coordX q) (1/coordY q) / Pi (1/coordX p) (1/coordY p))^2
    subActivity (iterateFace 5 p) (iterateFace 5 q) = mu*subActivity p q ∧
    subActivity (iterateFace 5 q) (iterateFace 5 p) = mu⁻¹*subActivity q p := by
  have hP : Regular ((1:K),1/coordX p,1/coordY p) := ⟨one_ne_zero,hp.2.2⟩
  have hQ : Regular ((1:K),1/coordX q,1/coordY q) := ⟨one_ne_zero,hq.2.2⟩
  have h := return_reciprocal (subActivity p q) (subActivity q p)
    (1/coordX p) (1/coordY p) (1/coordX q) (1/coordY q)
    (subActivity_ne_zero p q hp.1 hq.1) (subActivity_ne_zero q p hq.1 hp.1) hP hQ
  have h1 := state_iterate 5 p q hp hq
  have h2 := state_iterate 5 q p hq hp
  change state (iterateFace 5 p) (iterateFace 5 q) = J5 (state p q) at h1
  change state (iterateFace 5 q) (iterateFace 5 p) = J5 (state q p) at h2
  exact ⟨congrArg S.a (h1.trans h.1),congrArg S.a (h2.trans h.2)⟩

def exampleP : BinaryWeights ℚ := ![1,1,1,1,1/3,1,1/2]
def exampleQ : BinaryWeights ℚ := ![1,1,1,1,1/4,1,1/2]

private theorem exampleP_0 : exampleP 0 = 1 := by rfl
private theorem exampleP_1 : exampleP 1 = 1 := by rfl
private theorem exampleP_2 : exampleP 2 = 1 := by rfl
private theorem exampleP_3 : exampleP 3 = 1 := by rfl
private theorem exampleP_4 : exampleP 4 = 1/3 := by rfl
private theorem exampleP_5 : exampleP 5 = 1 := by rfl
private theorem exampleP_6 : exampleP 6 = 1/2 := by rfl
private theorem exampleQ_0 : exampleQ 0 = 1 := by rfl
private theorem exampleQ_1 : exampleQ 1 = 1 := by rfl
private theorem exampleQ_2 : exampleQ 2 = 1 := by rfl
private theorem exampleQ_3 : exampleQ 3 = 1 := by rfl
private theorem exampleQ_4 : exampleQ 4 = 1/4 := by rfl
private theorem exampleQ_5 : exampleQ 5 = 1 := by rfl
private theorem exampleQ_6 : exampleQ 6 = 1/2 := by rfl

theorem exampleP_good : Good exampleP := by
  constructor
  · intro i
    fin_cases i <;> norm_num [exampleP]
  · norm_num [Regular,coordinates,activity,coordX,coordY,exampleP_0,exampleP_1,exampleP_2,exampleP_3,exampleP_4,exampleP_5,exampleP_6]

theorem exampleQ_good : Good exampleQ := by
  constructor
  · intro i
    fin_cases i <;> norm_num [exampleQ]
  · norm_num [Regular,coordinates,activity,coordX,coordY,exampleQ_0,exampleQ_1,exampleQ_2,exampleQ_3,exampleQ_4,exampleQ_5,exampleQ_6]

def blocks {K : Type*} [Field K] : ℕ → BinaryWeights K → BinaryWeights K
  | 0,w => w
  | n+1,w => iterateFace 5 (blocks n w)

theorem blocks_good {K : Type*} [Field K] (n : ℕ) (w : BinaryWeights K)
    (h : Good w) : Good (blocks n w) := by
  induction n with
  | zero => exact h
  | succ n ih => exact good_iterate 5 _ ih

theorem realized_orbit (n : ℕ) :
    state (blocks n exampleP) (blocks n exampleQ) = exampleOrbit n := by
  induction n with
  | zero =>
    change state exampleP exampleQ = _
    norm_num [state,subActivity,coordX,coordY,exampleOrbit,exampleP_0,exampleP_1,exampleP_2,exampleP_3,exampleP_4,exampleP_5,exampleP_6,exampleQ_0,exampleQ_1,exampleQ_2,exampleQ_3,exampleQ_4,exampleQ_5,exampleQ_6]
  | succ n ih =>
    rw [blocks,blocks,exampleOrbit]
    have h := state_iterate 5 (blocks n exampleP) (blocks n exampleQ)
      (blocks_good n exampleP exampleP_good) (blocks_good n exampleQ exampleQ_good)
    change state (iterateFace 5 (blocks n exampleP)) (iterateFace 5 (blocks n exampleQ)) =
      J5 (state (blocks n exampleP) (blocks n exampleQ)) at h
    rw [h,ih]

/-- An injective infinite orbit of actual pairs of full-support face weights. -/
theorem actual_orbit_injective :
    Function.Injective (fun n => (blocks n exampleP,blocks n exampleQ)) := by
  intro n m h
  apply exampleOrbit_injective
  have he := congrArg (fun p : BinaryWeights ℚ × BinaryWeights ℚ => state p.1 p.2) h
  exact (realized_orbit n).symm.trans (he.trans (realized_orbit m))

end Paper.InversionA4
