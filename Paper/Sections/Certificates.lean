import Paper.Prelude

namespace Paper.Certificates

/-- Identity (3.8), in any commutative ring. -/
theorem binary_certificate_identity {K : Type*} [CommRing K]
    (A D p0 p1 p3 p5 p6 r0 r2 r5 r6 : K) :
    A * D ^ 2 * (r5 * p3 * r2) =
      r6 * (p6 * r5 - A * p1 * r0) + A * r0 * (p1 * r6 - D * p0 * r5)
        - r5 * (p6 * r6 - D * p5 * r5)
        - D * r5 * (p5 * r5 - A * p0 * r0 - A * D * p3 * r2) := by
  ring

/-- Vanishing of E₁,…,E₄ and of the product in Theorem 3.1. -/
theorem binary_certificate {K : Type*} [Field K] {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    {p0 p1 p3 p4 p5 p6 r0 r2 r3 r4 r5 r6 : K}
    (e1 : p0 * r3 + D * p3 * r4 - B * p1 * r0 = 0)
    (e2 : A * p0 * r3 + A * D * p3 * r4 - B * p6 * r5 = 0)
    (e3 : B * p0 * r5 - p3 * r0 - A * p4 * r3 = 0)
    (e4 : B * p1 * r6 - D * p3 * r0 - A * D * p4 * r3 = 0)
    (e5 : B * C * p5 * r5 - p3 * r2 - A * p4 * r4 = 0)
    (e6 : B * C * p6 * r6 - D * p3 * r2 - A * D * p4 * r4 = 0)
    (e7 : A * D * p3 * r2 + A * p0 * r0 - p5 * r5 = 0) :
    p6 * r5 - A * p1 * r0 = 0 ∧
    p1 * r6 - D * p0 * r5 = 0 ∧
    p6 * r6 - D * p5 * r5 = 0 ∧
    p5 * r5 - A * p0 * r0 - A * D * p3 * r2 = 0 ∧
    r5 * p3 * r2 = 0 := by
  have E1 : p6 * r5 - A * p1 * r0 = 0 := by
    have h : B * (p6 * r5 - A * p1 * r0) = 0 := by linear_combination A * e1 - e2
    exact (mul_eq_zero.mp h).resolve_left hB
  have E2 : p1 * r6 - D * p0 * r5 = 0 := by
    have h : B * (p1 * r6 - D * p0 * r5) = 0 := by linear_combination e4 - D * e3
    exact (mul_eq_zero.mp h).resolve_left hB
  have E3 : p6 * r6 - D * p5 * r5 = 0 := by
    have h : (B * C) * (p6 * r6 - D * p5 * r5) = 0 := by linear_combination e6 - D * e5
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hB hC)
  have E4 : p5 * r5 - A * p0 * r0 - A * D * p3 * r2 = 0 := by linear_combination -e7
  have h := binary_certificate_identity A D p0 p1 p3 p5 p6 r0 r2 r5 r6
  rw [E1, E2, E3, E4] at h
  refine ⟨E1, E2, E3, E4, ?_⟩
  apply Or.resolve_left (mul_eq_zero.mp (show A * D ^ 2 * (r5 * p3 * r2) = 0 by simpa using h))
  exact mul_ne_zero hA (pow_ne_zero 2 hD)

/-- Identity (3.17) for the type t and the opposite type. -/
theorem a4_certificate_identity {K : Type*} [CommRing K]
    (A D ρ : Fin 2 → K) (p r : Fin 2 → Fin 7 → K) (t : Fin 2) :
    ρ t * A t * A (1 - t) * D t * (r t 5 * p t 2 * r t 3) =
      ρ t * (r t 6 * (p t 6 * r t 5 - A t * p t 1 * r t 0)
        + A t * r t 0 * (p t 1 * r t 6 - D t * p t 0 * r t 5)
        - r t 5 * (p t 6 * r t 6 - D t * p t 5 * r t 5))
      - D t * r t 5 * (ρ t * p t 5 * r t 5 - A t * p (1 - t) 0 * r (1 - t) 0
        - A t * D t * p (1 - t) 3 * r (1 - t) 2)
      - A t * D t * r t 5 * (p (1 - t) 0 * r (1 - t) 0
        + D t * p (1 - t) 3 * r (1 - t) 2 - ρ t * p t 0 * r t 0
        - ρ t * A (1 - t) * p t 2 * r t 3) := by
  ring

/-- Vanishing of G₁,…,G₅ and of the product in Theorem 3.3, for both types. -/
theorem a4_certificate {K : Type*} [Field K] {A B C D ρ : Fin 2 → K}
    (hA : ∀ t, A t ≠ 0) (hB : ∀ t, B t ≠ 0) (hC : ∀ t, C t ≠ 0)
    (hD : ∀ t, D t ≠ 0) (hρ : ∀ t, ρ t ≠ 0)
    (p r : Fin 2 → Fin 7 → K)
    (s1 : ∀ t : Fin 2, p (1 - t) 0 * r (1 - t) 3 + D t * p (1 - t) 3 * r (1 - t) 4
      - ρ t * B (1 - t) * p t 1 * r t 0 = 0)
    (s2 : ∀ t : Fin 2, A t * p (1 - t) 0 * r (1 - t) 3
      + A t * D t * p (1 - t) 3 * r (1 - t) 4 - ρ t * B (1 - t) * p t 6 * r t 5 = 0)
    (s3 : ∀ t : Fin 2, B (1 - t) * p t 0 * r t 5
      - ρ (1 - t) * (p (1 - t) 3 * r (1 - t) 0 + A t * p (1 - t) 4 * r (1 - t) 3) = 0)
    (s4 : ∀ t : Fin 2, B (1 - t) * p t 1 * r t 6
      - ρ (1 - t) * D t * (p (1 - t) 3 * r (1 - t) 0 + A t * p (1 - t) 4 * r (1 - t) 3) = 0)
    (s5 : ∀ t : Fin 2, B (1 - t) * C (1 - t) * p t 5 * r t 5
      - ρ (1 - t) * (p (1 - t) 3 * r (1 - t) 2 + A t * p (1 - t) 4 * r (1 - t) 4) = 0)
    (s6 : ∀ t : Fin 2, B (1 - t) * C (1 - t) * p t 6 * r t 6
      - ρ (1 - t) * D t * (p (1 - t) 3 * r (1 - t) 2 + A t * p (1 - t) 4 * r (1 - t) 4) = 0)
    (s7 : ∀ t : Fin 2, A t * p (1 - t) 0 * r (1 - t) 0
      + A t * D t * p (1 - t) 3 * r (1 - t) 2 - ρ t * p t 5 * r t 5 = 0)
    (s8 : ∀ t : Fin 2, p (1 - t) 0 * r (1 - t) 0 + D t * p (1 - t) 3 * r (1 - t) 2
      - ρ t * (p t 0 * r t 0 + A (1 - t) * p t 2 * r t 3) = 0) :
    ∀ t : Fin 2,
      p t 6 * r t 5 - A t * p t 1 * r t 0 = 0 ∧
      p t 1 * r t 6 - D t * p t 0 * r t 5 = 0 ∧
      p t 6 * r t 6 - D t * p t 5 * r t 5 = 0 ∧
      ρ t * p t 5 * r t 5 - A t * p (1 - t) 0 * r (1 - t) 0
        - A t * D t * p (1 - t) 3 * r (1 - t) 2 = 0 ∧
      p (1 - t) 0 * r (1 - t) 0 + D t * p (1 - t) 3 * r (1 - t) 2
        - ρ t * p t 0 * r t 0 - ρ t * A (1 - t) * p t 2 * r t 3 = 0 ∧
      r t 5 * p t 2 * r t 3 = 0 := by
  intro t
  have G1 : p t 6 * r t 5 - A t * p t 1 * r t 0 = 0 := by
    have h : (ρ t * B (1 - t)) * (p t 6 * r t 5 - A t * p t 1 * r t 0) = 0 := by
      linear_combination A t * s1 t - s2 t
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (hρ t) (hB (1 - t)))
  have G2 : p t 1 * r t 6 - D t * p t 0 * r t 5 = 0 := by
    have h : B (1 - t) * (p t 1 * r t 6 - D t * p t 0 * r t 5) = 0 := by
      linear_combination s4 t - D t * s3 t
    exact (mul_eq_zero.mp h).resolve_left (hB (1 - t))
  have G3 : p t 6 * r t 6 - D t * p t 5 * r t 5 = 0 := by
    have h : (B (1 - t) * C (1 - t)) * (p t 6 * r t 6 - D t * p t 5 * r t 5) = 0 := by
      linear_combination s6 t - D t * s5 t
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (hB (1 - t)) (hC (1 - t)))
  have G4 : ρ t * p t 5 * r t 5 - A t * p (1 - t) 0 * r (1 - t) 0
      - A t * D t * p (1 - t) 3 * r (1 - t) 2 = 0 := by linear_combination -s7 t
  have G5 : p (1 - t) 0 * r (1 - t) 0 + D t * p (1 - t) 3 * r (1 - t) 2
      - ρ t * p t 0 * r t 0 - ρ t * A (1 - t) * p t 2 * r t 3 = 0 := by
    linear_combination s8 t
  have h := a4_certificate_identity A D ρ p r t
  rw [G1, G2, G3, G4, G5] at h
  have hn : ρ t * A t * A (1 - t) * D t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hρ t) (hA t)) (hA (1 - t))) (hD t)
  refine ⟨G1, G2, G3, G4, G5, ?_⟩
  exact (mul_eq_zero.mp (show ρ t * A t * A (1 - t) * D t * (r t 5 * p t 2 * r t 3) = 0 by
    simpa using h)).resolve_left hn

end Paper.Certificates
