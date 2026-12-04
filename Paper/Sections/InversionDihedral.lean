import Paper.Sections.InversionGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Paper.InversionGroup

section Group

variable {G : Type*} [Group G]

def rotAt (R : G) (i : ZMod 5) : G := R ^ i.val

theorem rotAt_zero (R : G) : rotAt R 0 = 1 := by
  simp [rotAt]

theorem rotAt_one (R : G) : rotAt R 1 = R := by
  simp [rotAt, ZMod.val_one'']

theorem rotAt_add (R : G) (hR : R ^ 5 = 1) (i j : ZMod 5) :
    rotAt R (i+j) = rotAt R i * rotAt R j := by
  unfold rotAt
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ hR
  change (i+j).val % 5 = (i.val+j.val) % 5
  rw [ZMod.val_add, Nat.mod_mod]

theorem rotAt_neg (R : G) (hR : R ^ 5 = 1) (i : ZMod 5) :
    rotAt R (-i) = (rotAt R i)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← rotAt_add R hR, neg_add_cancel, rotAt_zero]

private theorem power_move (R S : G) (hm : R*S = S*R⁻¹) (n : ℕ) :
    R^n * S = S * (R⁻¹)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      R^(n+1)*S = R^n*(R*S) := by rw [pow_succ, mul_assoc]
      _ = R^n*(S*R⁻¹) := by rw [hm]
      _ = (R^n*S)*R⁻¹ := by rw [mul_assoc]
      _ = (S*(R⁻¹)^n)*R⁻¹ := by rw [ih]
      _ = S*(R⁻¹)^(n+1) := by rw [pow_succ, mul_assoc]

theorem rotAt_move (R S : G) (hR : R^5=1) (hm : R*S=S*R⁻¹)
    (i : ZMod 5) : rotAt R i * S = S * rotAt R (-i) := by
  rw [rotAt_neg R hR]
  unfold rotAt
  rw [power_move R S hm, inv_pow]

def dihedralWord (R S : G) : DihedralGroup 5 → G
  | .r i => rotAt R i
  | .sr i => S * rotAt R i

/-- The defining dihedral multiplication table is respected, not just the
    two involution equations. -/
def dihedralHom (R S : G) (hR : R^5=1) (hS : S*S=1)
    (hm : R*S=S*R⁻¹) : DihedralGroup 5 →* G where
  toFun := dihedralWord R S
  map_one' := by
    change rotAt R 0 = 1
    exact rotAt_zero R
  map_mul' := by
    intro a b
    cases a with
    | r i =>
      cases b with
      | r j =>
        exact rotAt_add R hR i j
      | sr j =>
        change S*rotAt R (j-i) = rotAt R i*(S*rotAt R j)
        calc
          S*rotAt R (j-i) = S*(rotAt R (-i)*rotAt R j) := by
            rw [← rotAt_add R hR, sub_eq_add_neg, add_comm j (-i)]
          _ = (S*rotAt R (-i))*rotAt R j := by rw [mul_assoc]
          _ = (rotAt R i*S)*rotAt R j := by rw [rotAt_move R S hR hm]
          _ = rotAt R i*(S*rotAt R j) := by rw [mul_assoc]
    | sr i =>
      cases b with
      | r j =>
        change S*rotAt R (i+j) = (S*rotAt R i)*rotAt R j
        rw [rotAt_add R hR, mul_assoc]
      | sr j =>
        change rotAt R (j-i) = (S*rotAt R i)*(S*rotAt R j)
        symm
        calc
          (S*rotAt R i)*(S*rotAt R j) = S*(rotAt R i*S)*rotAt R j := by
            simp only [mul_assoc]
          _ = S*(S*rotAt R (-i))*rotAt R j := by rw [rotAt_move R S hR hm]
          _ = rotAt R (-i)*rotAt R j := by rw [← mul_assoc S S, hS, one_mul]
          _ = rotAt R (j-i) := by rw [← rotAt_add R hR, sub_eq_add_neg, add_comm j (-i)]

theorem rotAt_injective (R : G) (hord : orderOf R = 5) :
    Function.Injective (rotAt R) := by
  intro i j h
  have he : i.val ≡ j.val [MOD orderOf R] := pow_eq_pow_iff_modEq.mp h
  rw [hord] at he
  change i.val % 5 = j.val % 5 at he
  rw [Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)] at he
  exact ZMod.val_injective 5 he

private theorem rotation_not_reflection (R S : G) (hR : R^5=1)
    (hS : S*S=1) (hSne : S≠1) (i j : ZMod 5) :
    rotAt R i ≠ S*rotAt R j := by
  intro he
  have hs : S = rotAt R (i-j) := by
    calc
      S = (S*rotAt R j)*(rotAt R j)⁻¹ := by simp [mul_assoc]
      _ = rotAt R i*(rotAt R j)⁻¹ := by rw [he]
      _ = rotAt R (i-j) := by rw [← rotAt_neg R hR, ← rotAt_add R hR, sub_eq_add_neg]
  have hf : S^5=1 := by
    rw [hs, rotAt, ← pow_mul, Nat.mul_comm (i-j).val 5, pow_mul, hR, one_pow]
  have hsq : S^2=1 := by simpa [pow_two] using hS
  have hf' : S^5=S := by
    calc
      S^5 = (S^2)^2*S := by group
      _ = S := by rw [hsq, one_pow, one_mul]
  exact hSne (hf'.symm.trans hf)

/-- The homomorphism is faithful as soon as the rotation has order five
    and the reflection is nontrivial; the two cosets cannot coincide. -/
theorem dihedralHom_injective (R S : G) (hR : R^5=1) (hS : S*S=1)
    (hm : R*S=S*R⁻¹) (hord : orderOf R = 5) (hSne : S≠1) :
    Function.Injective (dihedralHom R S hR hS hm) := by
  intro a b h
  cases a with
  | r i =>
    cases b with
    | r j =>
      exact congrArg DihedralGroup.r (rotAt_injective R hord h)
    | sr j =>
      exact False.elim (rotation_not_reflection R S hR hS hSne i j h)
  | sr i =>
    cases b with
    | r j =>
      exact False.elim (rotation_not_reflection R S hR hS hSne j i h.symm)
    | sr j =>
      have he : S*rotAt R i = S*rotAt R j := h
      exact congrArg DihedralGroup.sr (rotAt_injective R hord (mul_left_cancel he))

end Group

theorem firstPerm_ne_one (K : Type*) [Field K] [CharZero K] :
    firstPerm K ≠ 1 := by
  intro he
  let s : Chart K := ⟨(1,2,3), by norm_num [Regular]⟩
  have hs := congrArg (fun e : Equiv.Perm (Chart K) => (e s).val.2.1) he
  change (1 - (3 : K)) / 2 = 2 at hs
  norm_num at hs

theorem rotation_move (K : Type*) [Field K] :
    rotation K * firstPerm K = firstPerm K * (rotation K)⁻¹ := by
  have h := reflection_relation K
  calc
    rotation K * firstPerm K =
        firstPerm K * (firstPerm K * rotation K * firstPerm K) := by
      simp only [← mul_assoc, firstPerm_square, one_mul]
    _ = firstPerm K * (rotation K)⁻¹ := by rw [h]

def inversionHom (K : Type*) [Field K] : DihedralGroup 5 →* Equiv.Perm (Chart K) :=
  dihedralHom (rotation K) (firstPerm K) (rotation_pow_five K)
    (firstPerm_square K) (rotation_move K)

theorem inversionHom_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (inversionHom K) :=
  dihedralHom_injective _ _ _ _ _ (rotation_order K) (firstPerm_ne_one K)

def generated (K : Type*) [Field K] : Subgroup (Equiv.Perm (Chart K)) :=
  Subgroup.closure ({firstPerm K, secondPerm K} : Set (Equiv.Perm (Chart K)))

theorem inversionHom_range (K : Type*) [Field K] :
    (inversionHom K).range = generated K := by
  have hS : firstPerm K ∈ generated K := Subgroup.subset_closure (by simp)
  have hU : secondPerm K ∈ generated K := Subgroup.subset_closure (by simp)
  have hR : rotation K ∈ generated K := mul_mem hU hS
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    cases a with
    | r i =>
      exact pow_mem hR i.val
    | sr i =>
      exact mul_mem hS (pow_mem hR i.val)
  · unfold generated
    apply (Subgroup.closure_le ((inversionHom K).range)).2
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · refine ⟨DihedralGroup.sr 0, ?_⟩
      change firstPerm K * rotAt (rotation K) 0 = firstPerm K
      rw [rotAt_zero, mul_one]
    · refine ⟨DihedralGroup.sr (-1), ?_⟩
      change firstPerm K * rotAt (rotation K) (-1) = secondPerm K
      rw [rotAt_neg (rotation K) (rotation_pow_five K), rotAt_one,
        ← rotation_move K, rotation, mul_assoc, firstPerm_square, mul_one]

/-- The generated inversion group is isomorphic to the order-ten dihedral group. -/
noncomputable def inversionGroupEquiv (K : Type*) [Field K] [CharZero K] :
    DihedralGroup 5 ≃* generated K := by
  let f : DihedralGroup 5 →* generated K :=
    (inversionHom K).codRestrict (generated K) (fun x => by
      rw [← inversionHom_range K]
      exact ⟨x,rfl⟩)
  apply MulEquiv.ofBijective f
  constructor
  · intro a b h
    apply inversionHom_injective K
    exact congrArg Subtype.val h
  · intro b
    have hb : b.val ∈ (inversionHom K).range := by
      rw [inversionHom_range K]
      exact b.property
    obtain ⟨a,ha⟩ := hb
    exact ⟨a, Subtype.ext ha⟩

theorem inversion_group_card (K : Type*) [Field K] [CharZero K] :
    Nat.card (generated K) = 10 := by
  rw [← Nat.card_congr (inversionGroupEquiv K).toEquiv, DihedralGroup.nat_card]

end Paper.InversionGroup
