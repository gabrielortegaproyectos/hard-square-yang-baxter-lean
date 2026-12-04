import Paper.Sections.InversionGroup

namespace Paper.InversionGroup

open Paper.InversionDegeneracy

/-- The second inversion in original X,Y coordinates. -/
theorem baxter_I2 {K : Type*} [Field K] (z X Y : K)
    (hz : z ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hx1 : X ≠ 1) :
    baxterF ((X - 1)^2 / (X^4 * z)) X (X / ((X - 1) * Y)) =
      baxterF z X Y / (z * X * Y^2) := by
  unfold baxterF
  field_simp [hz, hx, hy, sub_ne_zero.mpr hx1]; ring

/-- The first inversion follows by the symmetry of the polynomial. -/
theorem baxter_I1 {K : Type*} [Field K] (z X Y : K)
    (hz : z ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hy1 : Y ≠ 1) :
    baxterF ((Y - 1)^2 / (Y^4 * z)) (Y / ((Y - 1) * X)) Y =
      baxterF z X Y / (z * X^2 * Y) := by
  unfold baxterF
  field_simp [hz, hx, hy, sub_ne_zero.mpr hy1]; ring

theorem baxter_I1_preserves {K : Type*} [Field K] (z X Y : K)
    (hz : z ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hy1 : Y ≠ 1)
    (h : baxterF z X Y = 0) :
    baxterF ((Y - 1)^2 / (Y^4 * z)) (Y / ((Y - 1) * X)) Y = 0 := by
  rw [baxter_I1 z X Y hz hx hy hy1, h, zero_div]

theorem baxter_I2_preserves {K : Type*} [Field K] (z X Y : K)
    (hz : z ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hx1 : X ≠ 1)
    (h : baxterF z X Y = 0) :
    baxterF ((X - 1)^2 / (X^4 * z)) X (X / ((X - 1) * Y)) = 0 := by
  rw [baxter_I2 z X Y hz hx hy hx1, h, zero_div]

end Paper.InversionGroup
