import Paper.Sections.Support

namespace Paper.InversionDegeneracy

open Paper.FaceEquation Paper.Support

/-- The variable heights in the first diagonal reading are the row b and column c. -/
def blockBC {K : Type*} [Zero K] (w : BinaryWeights K) : Matrix Bit Bit K :=
  fun b c => binary w 0 b c 0

/-- In the second reading the row is a and the column is d. -/
def blockAD {K : Type*} [Zero K] (w : BinaryWeights K) : Matrix Bit Bit K :=
  fun a d => binary w a 0 0 d

theorem blockBC_entries {K : Type*} [Zero K] (w : BinaryWeights K) :
    blockBC w = !![w 0, w 2; w 3, w 4] := by
  ext b c
  fin_cases b <;> fin_cases c <;> rfl

theorem blockAD_entries {K : Type*} [Zero K] (w : BinaryWeights K) :
    blockAD w = !![w 0, w 1; w 5, w 6] := by
  ext a d
  fin_cases a <;> fin_cases d <;> rfl

/-- For each other fixed diagonal, only the complementary pair (0,0) is admissible.
    The effective blocks in the first reading are the singleton weights 1,5,6. -/
theorem singleton_BC {K : Type*} [Zero K] (w : BinaryWeights K) :
    (∀ b c : Bit, binary w 0 b c 1 = if b = 0 ∧ c = 0 then w 1 else 0) ∧
    (∀ b c : Bit, binary w 1 b c 0 = if b = 0 ∧ c = 0 then w 5 else 0) ∧
    (∀ b c : Bit, binary w 1 b c 1 = if b = 0 ∧ c = 0 then w 6 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro b c
    fin_cases b <;> fin_cases c <;> rfl

/-- The singleton weights in the second reading are 2,3,4. -/
theorem singleton_AD {K : Type*} [Zero K] (w : BinaryWeights K) :
    (∀ a d : Bit, binary w a 0 1 d = if a = 0 ∧ d = 0 then w 2 else 0) ∧
    (∀ a d : Bit, binary w a 1 0 d = if a = 0 ∧ d = 0 then w 3 else 0) ∧
    (∀ a d : Bit, binary w a 1 1 d = if a = 0 ∧ d = 0 then w 4 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro a d
    fin_cases a <;> fin_cases d <;> rfl

def delta1 {K : Type*} [CommRing K] (w : BinaryWeights K) : K :=
  w 0 * w 4 - w 2 * w 3

def delta2 {K : Type*} [CommRing K] (w : BinaryWeights K) : K :=
  w 0 * w 6 - w 1 * w 5

theorem det_blockBC {K : Type*} [CommRing K] (w : BinaryWeights K) :
    (blockBC w).det = delta1 w := by
  rw [blockBC_entries, Matrix.det_fin_two]; rfl

theorem det_blockAD {K : Type*} [CommRing K] (w : BinaryWeights K) :
    (blockAD w).det = delta2 w := by
  rw [blockAD_entries, Matrix.det_fin_two]; rfl

def coordX {K : Type*} [Field K] (w : BinaryWeights K) : K :=
  w 0 * w 6 / (w 1 * w 5)

def coordY {K : Type*} [Field K] (w : BinaryWeights K) : K :=
  w 0 * w 4 / (w 2 * w 3)

def activity {K : Type*} [Field K] (w : BinaryWeights K) : K :=
  w 1 * w 2 * w 3 * w 5 / w 0 ^ 4

/-- Recovery of the scale and all four corner factors from the empty weight. -/
theorem normalized_pure {K : Type*} [Field K] (w : BinaryWeights K)
    (h0 : w 0 ≠ 0) (h1 : delta1 w = 0) (h2 : delta2 w = 0) :
    w = fun i => w 0 * pureFace (w 5 / w 0) (w 3 / w 0)
      (w 2 / w 0) (w 1 / w 0) i := by
  unfold delta1 at h1
  unfold delta2 at h2
  have h4 : w 4 = w 3 * w 2 / w 0 := by
    apply (eq_div_iff h0).2
    linear_combination h1
  have h6 : w 6 = w 5 * w 1 / w 0 := by
    apply (eq_div_iff h0).2
    linear_combination h2
  funext i
  fin_cases i
  · simp [pureFace]
  · simp [pureFace]
    field_simp [h0]
  · simp [pureFace]
    field_simp [h0]
  · simp [pureFace]
    field_simp [h0]
  · change w 4 = w 0 * (w 3 / w 0 * (w 2 / w 0))
    rw [h4]
    field_simp [h0]
  · simp [pureFace]
    field_simp [h0]
  · change w 6 = w 0 * (w 5 / w 0 * (w 1 / w 0))
    rw [h6]
    field_simp [h0]

/-- Both determinants vanish precisely on the scaled pure full-support faces. -/
theorem degenerate_iff_pure {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) :
    delta1 w = 0 ∧ delta2 w = 0 ↔
      ∃ s A B C D : K, s ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
        w = fun i => s * pureFace A B C D i := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨w 0, w 5 / w 0, w 3 / w 0, w 2 / w 0, w 1 / w 0,
      hw 0, div_ne_zero (hw 5) (hw 0), div_ne_zero (hw 3) (hw 0),
      div_ne_zero (hw 2) (hw 0), div_ne_zero (hw 1) (hw 0),
      normalized_pure w (hw 0) h1 h2⟩
  · rintro ⟨s, A, B, C, D, _, _, _, _, _, he⟩
    rw [he]
    constructor
    · simp [delta1, pureFace]
      ring
    · simp [delta2, pureFace]
      ring

theorem delta1_iff_Y {K : Type*} [Field K] (w : BinaryWeights K)
    (hn : w 2 * w 3 ≠ 0) : delta1 w = 0 ↔ coordY w = 1 := by
  unfold delta1 coordY
  constructor
  · intro h
    apply (div_eq_iff hn).2
    linear_combination h
  · intro h
    have he := (div_eq_iff hn).1 h
    linear_combination he

theorem delta2_iff_X {K : Type*} [Field K] (w : BinaryWeights K)
    (hn : w 1 * w 5 ≠ 0) : delta2 w = 0 ↔ coordX w = 1 := by
  unfold delta2 coordX
  constructor
  · intro h
    apply (div_eq_iff hn).2
    linear_combination h
  · intro h
    have he := (div_eq_iff hn).1 h
    linear_combination he

theorem degeneracy_coordinates {K : Type*} [Field K] (w : BinaryWeights K)
    (hw : FullSupport w) :
    (delta1 w = 0 ∧ delta2 w = 0) ↔ (coordX w = 1 ∧ coordY w = 1) := by
  rw [delta1_iff_Y w (mul_ne_zero (hw 2) (hw 3)),
    delta2_iff_X w (mul_ne_zero (hw 1) (hw 5))]
  exact and_comm

/-- The hard-hexagon chart deliberately does not assume seven nonzero weights. -/
theorem hard_hexagon_degeneracy {K : Type*} [Field K] (w : BinaryWeights K)
    (h15 : w 1 * w 5 ≠ 0) (h23 : w 2 * w 3 ≠ 0)
    (hx : coordX w = 0) (hy : coordY w = 1) :
    delta1 w = 0 ∧ delta2 w ≠ 0 := by
  refine ⟨(delta1_iff_Y w h23).2 hy, ?_⟩
  intro hd
  have he := (delta2_iff_X w h15).1 hd
  rw [hx] at he
  exact zero_ne_one he

def hardHexagon {K : Type*} [Field K] (z : K) : BinaryWeights K :=
  ![1, 1, 1, 1, 1, z, 0]

theorem hard_hexagon_coordinates {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    coordX (hardHexagon z) = 0 ∧ coordY (hardHexagon z) = 1 ∧
    delta1 (hardHexagon z) = 0 ∧ delta2 (hardHexagon z) ≠ 0 := by
  simp [coordX, coordY, delta1, delta2, hardHexagon, hz]

/-- Baxter's polynomial F of Remark 3.6, in the coordinates X, Y of the paper. -/
def baxterF {K : Type*} [CommRing K] (z X Y : K) : K :=
  z * X * Y * (X * Y - X - Y) - (X - 1) * (Y - 1)

theorem baxter_Y_one {K : Type*} [CommRing K] (z X : K) :
    baxterF z X 1 = -z * X := by
  unfold baxterF
  ring

theorem baxter_X_one {K : Type*} [CommRing K] (z Y : K) :
    baxterF z 1 Y = -z * Y := by
  unfold baxterF
  ring

/-- No nonzero-coordinate hypothesis: the two hard-hexagon orientations
    are part of the conclusion, not excluded from the domain. -/
theorem baxter_degenerate {K : Type*} [Field K] (z X Y : K)
    (hz : z ≠ 0) (hF : baxterF z X Y = 0) :
    (Y = 1 → X = 0) ∧ (X = 1 → Y = 0) := by
  constructor
  · intro hy
    rw [hy, baxter_Y_one] at hF
    exact (mul_eq_zero.mp hF).resolve_left (neg_ne_zero.mpr hz)
  · intro hx
    rw [hx, baxter_X_one] at hF
    exact (mul_eq_zero.mp hF).resolve_left (neg_ne_zero.mpr hz)

end Paper.InversionDegeneracy
