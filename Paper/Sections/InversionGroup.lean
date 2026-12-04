import Paper.Sections.InversionDegeneracy

namespace Paper.InversionGroup

open Paper.InversionDegeneracy

abbrev State (K : Type*) := K × K × K

def gamma {K : Type*} [Field K] (x : K) : K := x ^ 2 * (1 - x) ^ 2

theorem gamma_ne_zero {K : Type*} [Field K] {x : K}
    (hx : x ≠ 0) (hx1 : x ≠ 1) : gamma x ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 hx)
    (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hx1)))

def I1 {K : Type*} [Field K] (s : State K) : State K :=
  (gamma s.2.2 / s.1, (1 - s.2.2) / s.2.1, s.2.2)

def I2 {K : Type*} [Field K] (s : State K) : State K :=
  (gamma s.2.1 / s.1, s.2.1, (1 - s.2.1) / s.2.2)

def T {K : Type*} [Field K] (s : State K) : State K := I2 (I1 s)

/-- The common nonsingular chart for all words in the two inversions.
    The last inequality excludes the zero of the third Lyness coordinate. -/
def Regular {K : Type*} [Field K] (s : State K) : Prop :=
  s.1 ≠ 0 ∧ s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 ∧
  s.2.1 ≠ 1 ∧ s.2.2 ≠ 1 ∧ s.2.1 + s.2.2 ≠ 1

def swap {K : Type*} (s : State K) : State K := (s.1, s.2.2, s.2.1)

theorem regular_swap {K : Type*} [Field K] (s : State K)
    (h : Regular s) : Regular (swap s) := by
  rcases h with ⟨hz, hx, hy, hx1, hy1, hxy⟩
  exact ⟨hz, hy, hx, hy1, hx1, by
    change s.2.2 + s.2.1 ≠ 1
    rw [add_comm]
    exact hxy⟩

theorem I1_regular {K : Type*} [Field K] (s : State K)
    (h : Regular s) : Regular (I1 s) := by
  rcases s with ⟨z,x,y⟩
  rcases h with ⟨hz, hx, hy, hx1, hy1, hxy⟩
  have hn : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  refine ⟨div_ne_zero (gamma_ne_zero hy hy1) hz, div_ne_zero hn hx,
    hy, ?_, hy1, ?_⟩
  · change (1 - y) / x ≠ 1
    intro he
    apply hxy
    have hh := (div_eq_iff hx).mp he
    linear_combination -hh
  · change (1 - y) / x + y ≠ 1
    intro he
    have hh : (1 - y) / x = 1 - y := by linear_combination he
    have hk := (div_eq_iff hx).mp hh
    have hz' : (1 - y) * (1 - x) = 0 := by linear_combination hk
    exact (mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm hx1))) hz'

theorem I2_regular {K : Type*} [Field K] (s : State K)
    (h : Regular s) : Regular (I2 s) := by
  change Regular (swap (I1 (swap s)))
  exact regular_swap _ (I1_regular _ (regular_swap _ h))

/-- The individual inversion only needs its own denominator conditions. -/
theorem I1_involutive {K : Type*} [Field K] (z x y : K)
    (hz : z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hy1 : y ≠ 1) :
    I1 (I1 (z,x,y)) = (z,x,y) := by
  have hg := gamma_ne_zero hy hy1
  have hn : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  apply Prod.ext
  · change gamma y / (gamma y / z) = z
    field_simp [hg, hz]
  · apply Prod.ext
    · change (1 - y) / ((1 - y) / x) = x
      field_simp [hn, hx]
    · rfl

theorem I2_involutive {K : Type*} [Field K] (z x y : K)
    (hz : z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) :
    I2 (I2 (z,x,y)) = (z,x,y) := by
  have hg := gamma_ne_zero hx hx1
  have hn : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  apply Prod.ext
  · change gamma x / (gamma x / z) = z
    field_simp [hg, hz]
  · apply Prod.ext
    · rfl
    · change (1 - x) / ((1 - x) / y) = y
      field_simp [hn, hy]

/-- One double inversion advances the Lyness pair by two positions. -/
theorem step_on {K : Type*} [Field K] {z x y u v : K}
    (hu : (1 - y) / x = u) (hv : (1 - u) / y = v) :
    T (z,x,y) = (gamma u / (gamma y / z),u,v) := by
  change (gamma ((1 - y) / x) / (gamma y / z), (1 - y) / x,
    (1 - (1 - y) / x) / y) = (gamma u / (gamma y / z),u,v)
  rw [hu, hv]

/-- The full five-term Lyness cycle, including the wraparound equations. -/
theorem lyness_cycle {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hxy : x + y ≠ 1) :
    let c := (1 - y) / x
    let d := (x + y - 1) / (x * y)
    let e := (1 - x) / y
    (1 - c) / y = d ∧ (1 - d) / c = e ∧
      (1 - e) / d = x ∧ (1 - x) / e = y := by
  dsimp
  have hxn : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hyn : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hsn : x + y - 1 ≠ 0 := sub_ne_zero.mpr hxy
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hx, hy]; ring
  · field_simp [hx, hy, hyn]; ring
  · field_simp [hx, hy, hsn]; ring
  · field_simp [hy, hxn]

set_option maxHeartbeats 1000000 in
/-- Return of all three coordinates after five double inversions.
    The activity proof cancels the five gamma ratios, not merely the Lyness pair. -/
theorem T_period_five {K : Type*} [Field K] (s : State K)
    (h : Regular s) : T (T (T (T (T s)))) = s := by
  rcases s with ⟨z,x,y⟩
  have hI := I1_regular (z,x,y) h
  have hT := I2_regular (I1 (z,x,y)) hI
  rcases h with ⟨hz,hx,hy,hx1,hy1,hxy⟩
  let c := (1 - y) / x
  let d := (x + y - 1) / (x * y)
  let e := (1 - x) / y
  have hC : (1 - y) / x = c := rfl
  obtain ⟨hD,hE,hX,hY⟩ : (1 - c) / y = d ∧ (1 - d) / c = e ∧
      (1 - e) / d = x ∧ (1 - x) / e = y :=
    lyness_cycle x y hx hy hx1 hy1 hxy
  have hc : c ≠ 0 := hI.2.1
  have hc1 : c ≠ 1 := hI.2.2.2.1
  have hd' : (1 - c) / y ≠ 0 := hT.2.2.1
  have hd1' : (1 - c) / y ≠ 1 := hT.2.2.2.2.1
  have hd : d ≠ 0 := hD ▸ hd'
  have hd1 : d ≠ 1 := hD ▸ hd1'
  have he : e ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)) hy
  have he1 : e ≠ 1 := by
    intro hh
    apply hxy
    have hh' := (div_eq_iff hy).mp (show (1 - x) / y = 1 from hh)
    linear_combination -hh'
  have gx := gamma_ne_zero hx hx1
  have gy := gamma_ne_zero hy hy1
  have gc := gamma_ne_zero hc hc1
  have gd := gamma_ne_zero hd hd1
  have ge := gamma_ne_zero he he1
  rw [step_on hC hD, step_on hE hX, step_on hY hC,
    step_on hD hE, step_on hX hY]
  apply Prod.ext
  · change gamma x / (gamma e /
      (gamma d / (gamma c /
      (gamma y / (gamma x /
      (gamma e / (gamma d / (gamma c / (gamma y / z))))))))) = z
    field_simp [gx, gy, gc, gd, ge, hz]
  · rfl

/-- The reduced inversions induce actual permutations of the common chart. -/
abbrev Chart (K : Type*) [Field K] := {s : State K // Regular s}

def firstPerm (K : Type*) [Field K] : Equiv.Perm (Chart K) where
  toFun s := ⟨I1 s.val, I1_regular _ s.property⟩
  invFun s := ⟨I1 s.val, I1_regular _ s.property⟩
  left_inv := by
    rintro ⟨⟨z,x,y⟩, h⟩
    exact Subtype.ext (I1_involutive z x y h.1 h.2.1 h.2.2.1 h.2.2.2.2.1)
  right_inv := by
    rintro ⟨⟨z,x,y⟩, h⟩
    exact Subtype.ext (I1_involutive z x y h.1 h.2.1 h.2.2.1 h.2.2.2.2.1)

def secondPerm (K : Type*) [Field K] : Equiv.Perm (Chart K) where
  toFun s := ⟨I2 s.val, I2_regular _ s.property⟩
  invFun s := ⟨I2 s.val, I2_regular _ s.property⟩
  left_inv := by
    rintro ⟨⟨z,x,y⟩, h⟩
    exact Subtype.ext (I2_involutive z x y h.1 h.2.1 h.2.2.1 h.2.2.2.1)
  right_inv := by
    rintro ⟨⟨z,x,y⟩, h⟩
    exact Subtype.ext (I2_involutive z x y h.1 h.2.1 h.2.2.1 h.2.2.2.1)

def rotation (K : Type*) [Field K] : Equiv.Perm (Chart K) :=
  secondPerm K * firstPerm K

theorem rotation_pow_five (K : Type*) [Field K] : rotation K ^ 5 = 1 := by
  apply Equiv.ext
  intro s
  apply Subtype.ext
  change T (T (T (T (T s.val)))) = s.val
  exact T_period_five s.val s.property

theorem rotation_ne_one (K : Type*) [Field K] [CharZero K] : rotation K ≠ 1 := by
  intro he
  let s : Chart K := ⟨(1,2,3), by norm_num [Regular]⟩
  have hs := congrArg (fun e : Equiv.Perm (Chart K) => (e s).val.2.1) he
  change (1 - (3 : K)) / 2 = 2 at hs
  norm_num at hs

theorem rotation_order (K : Type*) [Field K] [CharZero K] :
    orderOf (rotation K) = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (rotation_pow_five K) (rotation_ne_one K)

theorem firstPerm_square (K : Type*) [Field K] :
    firstPerm K * firstPerm K = 1 := by
  apply Equiv.ext
  rintro ⟨⟨z,x,y⟩,h⟩
  exact Subtype.ext (I1_involutive z x y h.1 h.2.1 h.2.2.1 h.2.2.2.2.1)

theorem secondPerm_square (K : Type*) [Field K] :
    secondPerm K * secondPerm K = 1 := by
  apply Equiv.ext
  rintro ⟨⟨z,x,y⟩,h⟩
  exact Subtype.ext (I2_involutive z x y h.1 h.2.1 h.2.2.1 h.2.2.2.1)

/-- Reflection conjugates the rotation to its inverse. -/
theorem reflection_relation (K : Type*) [Field K] :
    firstPerm K * rotation K * firstPerm K = (rotation K)⁻¹ := by
  have h1 : (firstPerm K)⁻¹ = firstPerm K := by
    apply inv_eq_of_mul_eq_one_left
    exact firstPerm_square K
  have h2 : (secondPerm K)⁻¹ = secondPerm K := by
    apply inv_eq_of_mul_eq_one_left
    exact secondPerm_square K
  simp only [rotation, mul_inv_rev, h1, h2, mul_assoc, firstPerm_square, mul_one]

end Paper.InversionGroup
