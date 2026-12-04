import Paper.Sections.InversionSurface

namespace Paper.InversionGroup

open Paper.FaceEquation Paper.Support Paper.InversionDegeneracy

/-- The actual blockwise inverse, in the fixed seven-entry order. -/
def inverseBC {K : Type*} [Field K] (w : BinaryWeights K) : BinaryWeights K :=
  ![w 4 / delta1 w, 1 / w 1, -w 2 / delta1 w, -w 3 / delta1 w,
    w 0 / delta1 w, 1 / w 5, 1 / w 6]

/-- Exchange the two diagonals by a reflection of the square. -/
def exchange {K : Type*} (w : BinaryWeights K) : BinaryWeights K :=
  ![w 0, w 2, w 1, w 5, w 6, w 3, w 4]

def inverseAD {K : Type*} [Field K] (w : BinaryWeights K) : BinaryWeights K :=
  exchange (inverseBC (exchange w))

theorem exchange_binary {K : Type*} [Zero K] (w : BinaryWeights K)
    (a b c d : Bit) : binary (exchange w) a b c d = binary w b a d c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

theorem exchange_full {K : Type*} [Zero K] (w : BinaryWeights K)
    (hw : FullSupport w) : FullSupport (exchange w) := by
  intro i
  fin_cases i
  · simpa [exchange] using hw 0
  · simpa [exchange] using hw 2
  · simpa [exchange] using hw 1
  · simpa [exchange] using hw 5
  · simpa [exchange] using hw 6
  · simpa [exchange] using hw 3
  · simpa [exchange] using hw 4

theorem exchange_delta {K : Type*} [CommRing K] (w : BinaryWeights K) :
    delta1 (exchange w) = delta2 w := by
  simp [delta1, delta2, exchange]

theorem inverseAD_entries {K : Type*} [Field K] (w : BinaryWeights K) :
    inverseAD w = ![w 6 / delta2 w, -w 1 / delta2 w, 1 / w 2, 1 / w 3,
      1 / w 4, -w 5 / delta2 w, w 0 / delta2 w] := by
  funext i
  fin_cases i <;> rfl

theorem inverseBC_full {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) (hd : delta1 w ≠ 0) : FullSupport (inverseBC w) := by
  intro i
  fin_cases i
  · simpa [inverseBC] using div_ne_zero (hw 4) hd
  · simpa [inverseBC] using div_ne_zero (one_ne_zero : (1 : K) ≠ 0) (hw 1)
  · simpa [inverseBC] using div_ne_zero (neg_ne_zero.mpr (hw 2)) hd
  · simpa [inverseBC] using div_ne_zero (neg_ne_zero.mpr (hw 3)) hd
  · simpa [inverseBC] using div_ne_zero (hw 0) hd
  · simpa [inverseBC] using div_ne_zero (one_ne_zero : (1 : K) ≠ 0) (hw 5)
  · simpa [inverseBC] using div_ne_zero (one_ne_zero : (1 : K) ≠ 0) (hw 6)

theorem inverseAD_full {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) (hd : delta2 w ≠ 0) : FullSupport (inverseAD w) :=
  exchange_full _ (inverseBC_full _ (exchange_full _ hw) (by rwa [exchange_delta]))

/-- Both matrix multiplication orders certify the inverse of the 2x2 block. -/
theorem inverseBC_block {K : Type*} [Field K] (w : BinaryWeights K)
    (hd : delta1 w ≠ 0) :
    blockBC (inverseBC w) * blockBC w = 1 ∧
    blockBC w * blockBC (inverseBC w) = 1 := by
  constructor
  all_goals
    rw [blockBC_entries, blockBC_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inverseBC]
  all_goals field_simp [hd]
  all_goals unfold delta1
  all_goals ring

theorem inverseAD_block {K : Type*} [Field K] (w : BinaryWeights K)
    (hd : delta2 w ≠ 0) :
    blockAD (inverseAD w) * blockAD w = 1 ∧
    blockAD w * blockAD (inverseAD w) = 1 := by
  constructor
  all_goals
    rw [blockAD_entries, blockAD_entries, inverseAD_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hd]
  all_goals unfold delta2
  all_goals ring

/-- The other diagonal blocks are scalars; their products are one. -/
theorem inverseBC_singletons {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) :
    inverseBC w 1 * w 1 = 1 ∧ inverseBC w 5 * w 5 = 1 ∧
      inverseBC w 6 * w 6 = 1 := by
  simp [inverseBC, hw 1, hw 5, hw 6]

theorem inverseAD_singletons {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) :
    inverseAD w 2 * w 2 = 1 ∧ inverseAD w 3 * w 3 = 1 ∧
      inverseAD w 4 * w 4 = 1 := by
  rw [inverseAD_entries]
  simp [hw 2, hw 3, hw 4]

def coordinates {K : Type*} [Field K] (w : BinaryWeights K) : State K :=
  (activity w, 1 / coordX w, 1 / coordY w)

theorem exchange_coordinates {K : Type*} [Field K] (w : BinaryWeights K) :
    coordinates (exchange w) = swap (coordinates w) := by
  apply Prod.ext
  · simp [coordinates, swap, activity, exchange]
    ring
  · apply Prod.ext
    · simp [coordinates, swap, coordX, coordY, exchange]
    · simp [coordinates, swap, coordX, coordY, exchange]

set_option maxHeartbeats 2000000 in
/-- Derivation of the first reduced birational map from the matrix inverse. -/
theorem inverseBC_coordinates {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) (hd : delta1 w ≠ 0) :
    coordinates (inverseBC w) = I1 (coordinates w) := by
  have hn : w 0 * w 4 - w 2 * w 3 ≠ 0 := hd
  apply Prod.ext
  · change activity (inverseBC w) = gamma (1 / coordY w) / activity w
    simp [activity, inverseBC, coordY, gamma, delta1]
    field_simp [hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hn]
  · apply Prod.ext
    · change 1 / coordX (inverseBC w) = (1 - 1 / coordY w) / (1 / coordX w)
      simp [coordX, coordY, inverseBC, delta1]
      field_simp [hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6, hn]
    · change 1 / coordY (inverseBC w) = 1 / coordY w
      simp [coordY, inverseBC, delta1]
      field_simp [hw 0, hw 2, hw 3, hw 4, hn]

theorem inverseAD_coordinates {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) (hd : delta2 w ≠ 0) :
    coordinates (inverseAD w) = I2 (coordinates w) := by
  have h := inverseBC_coordinates (exchange w) (exchange_full _ hw)
    (show delta1 (exchange w) ≠ 0 by rwa [exchange_delta])
  unfold inverseAD
  rw [exchange_coordinates, h, exchange_coordinates]
  rfl

/-- Conversion back to X,Y connects the reduced map to the polynomial identity. -/
theorem original_I1 {K : Type*} [Field K] (z X Y : K)
    (hz : z ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hy1 : Y ≠ 1) :
    I1 (z,1/X,1/Y) =
      ((Y-1)^2 / (Y^4*z), 1 / (Y / ((Y-1)*X)), 1/Y) := by
  apply Prod.ext
  · change gamma (1 / Y) / z = (Y - 1)^2 / (Y^4*z)
    unfold gamma
    field_simp [hz,hy]
  · apply Prod.ext
    · change (1 - 1/Y) / (1/X) = 1 / (Y / ((Y-1)*X))
      field_simp [hx,hy,sub_ne_zero.mpr hy1]
    · rfl

theorem original_I2 {K : Type*} [Field K] (z X Y : K)
    (hz : z ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hx1 : X ≠ 1) :
    I2 (z,1/X,1/Y) =
      ((X-1)^2 / (X^4*z), 1/X, 1 / (X / ((X-1)*Y))) := by
  apply Prod.ext
  · change gamma (1 / X) / z = (X - 1)^2 / (X^4*z)
    unfold gamma
    field_simp [hz,hx]
  · apply Prod.ext
    · rfl
    · change (1 - 1/X) / (1/Y) = 1 / (X / ((X-1)*Y))
      field_simp [hx,hy,sub_ne_zero.mpr hx1]

/-- Every full-support face has this normalized corner-factor form. -/
def decoratedFace {K : Type*} [Field K] (A B C D X Y : K) : BinaryWeights K :=
  ![1,D,C,B,B*C*Y,A,A*D*X]

theorem corner_form {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) :
    w = fun i => w 0 * decoratedFace (w 5 / w 0) (w 3 / w 0)
      (w 2 / w 0) (w 1 / w 0) (coordX w) (coordY w) i := by
  funext i
  fin_cases i
  · simp [decoratedFace]
  · simp [decoratedFace]
    field_simp [hw 0]
  · simp [decoratedFace]
    field_simp [hw 0]
  · simp [decoratedFace]
    field_simp [hw 0]
  · change w 4 = w 0 * (w 3 / w 0 * (w 2 / w 0) * coordY w)
    unfold coordY
    field_simp [hw 0, hw 2, hw 3]
  · simp [decoratedFace]
    field_simp [hw 0]
  · change w 6 = w 0 * (w 5 / w 0 * (w 1 / w 0) * coordX w)
    unfold coordX
    field_simp [hw 0, hw 1, hw 5]

theorem activity_corner_product {K : Type*} [Field K] (w : BinaryWeights K)
    (h0 : w 0 ≠ 0) :
    activity w = (w 5 / w 0) * (w 3 / w 0) * (w 2 / w 0) * (w 1 / w 0) := by
  unfold activity
  field_simp [h0]

end Paper.InversionGroup
