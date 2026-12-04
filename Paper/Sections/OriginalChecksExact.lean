import Paper.Sections.OriginalChecks
import Paper.Sections.FullBinary
import Paper.Sections.BinaryTransverseRank

namespace Paper.OriginalChecks

open Paper.FaceEquation

/-- Four polynomial combinations, independently of the zero-equation hypotheses. -/
theorem binary_combination_E1 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    B*(p 6*r 5-A*p 1*r 0) = A*residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 1 0 0 0 - residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 1 0 1 0 := by
  rw [binary_boundary_001000,binary_boundary_001010]
  ring

theorem binary_combination_E2 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    B*(p 1*r 6-D*p 0*r 5) = residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 1 0 1 0 0 - D*residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 1 0 0 := by
  rw [binary_boundary_010100,binary_boundary_000100]
  ring

theorem binary_combination_E3 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    B*C*(p 6*r 6-D*p 5*r 5) = residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 1 0 1 0 1 - D*residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 1 0 1 := by
  rw [binary_boundary_010101,binary_boundary_000101]
  ring

theorem binary_combination_E4 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    p 5*r 5-A*p 0*r 0-A*D*p 3*r 2 = -residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 0 1 0 := by
  rw [binary_boundary_000010]
  ring

theorem staggered_boundary_0_001000 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 0 0 0 1 0 0 0 =
      p 1 0 * r 1 3 + D 0 * p 1 3 * r 1 4 - rho 0 * B 1 * p 0 1 * r 0 0 := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem staggered_boundary_0_001010 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 0 0 0 1 0 1 0 =
      A 0 * p 1 0 * r 1 3 + A 0 * D 0 * p 1 3 * r 1 4 - rho 0 * B 1 * p 0 6 * r 0 5 := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem staggered_boundary_1_000100 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 1 0 0 0 1 0 0 =
      B 1 * p 0 0 * r 0 5 - rho 1 * (p 1 3 * r 1 0 + A 0 * p 1 4 * r 1 3) := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem staggered_boundary_1_010100 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 1 0 1 0 1 0 0 =
      B 1 * p 0 1 * r 0 6 - rho 1 * D 0 * (p 1 3 * r 1 0 + A 0 * p 1 4 * r 1 3) := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem staggered_boundary_1_000101 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 1 0 0 0 1 0 1 =
      B 1 * C 1 * p 0 5 * r 0 5 - rho 1 * (p 1 3 * r 1 2 + A 0 * p 1 4 * r 1 4) := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem staggered_boundary_1_010101 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 1 0 1 0 1 0 1 =
      B 1 * C 1 * p 0 6 * r 0 6 - rho 1 * D 0 * (p 1 3 * r 1 2 + A 0 * p 1 4 * r 1 4) := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem staggered_boundary_0_000010 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 0 0 0 0 0 1 0 =
      A 0 * p 1 0 * r 1 0 + A 0 * D 0 * p 1 3 * r 1 2 - rho 0 * p 0 5 * r 0 5 := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem staggered_boundary_0_000000 {K : Type*} [CommRing K]
    (A B C D rho : Bit → K) (p r : Types K) :
    staggeredResidual p (fun t => pureFace (A t) (B t) (C t) (D t)) r rho 0 0 0 0 0 0 0 =
      p 1 0 * r 1 0 + D 0 * p 1 3 * r 1 2 - rho 0 * (p 0 0 * r 0 0 + A 1 * p 0 2 * r 0 3) := by
  simp [staggeredResidual,Fin.sum_univ_two,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_001000 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 0 1 0 0 0 =
      P 0 0 0 0 * R 0 1 0 0 + D * P 0 1 0 0 * R 0 1 1 0 - rho * B * P 0 0 0 1 * R 0 0 0 0 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_001010 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 0 1 0 1 0 =
      A * P 0 0 0 0 * R 0 1 0 0 + A * D * P 0 1 0 0 * R 0 1 1 0 - rho * B * P 1 0 0 1 * R 1 0 0 0 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_000100 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 0 0 1 0 0 =
      B * P 0 0 0 0 * R 1 0 0 0 - rho * (P 0 1 0 0 * R 0 0 0 0 + A * P 0 1 1 0 * R 0 1 0 0) := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_010100 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 1 0 1 0 0 =
      B * P 0 0 0 1 * R 1 0 0 1 - rho * (D * P 0 1 0 0 * R 0 0 0 0 + A * D * P 0 1 1 0 * R 0 1 0 0) := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_000101 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 0 0 1 0 1 =
      B*C*P 1 0 0 0*R 1 0 0 0 - rho*(P 0 1 0 0*R 0 0 1 0+A*P 0 1 1 0*R 0 1 1 0) := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_010101 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 1 0 1 0 1 =
      B*C*P 1 0 0 1*R 1 0 0 1 - rho*(D*P 0 1 0 0*R 0 0 1 0+A*D*P 0 1 1 0*R 0 1 1 0) := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_000010 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 0 0 0 1 0 =
      A*D*P 0 1 0 0*R 0 0 1 0+A*P 0 0 0 0*R 0 0 0 0-rho*P 1 0 0 0*R 1 0 0 0-rho*A*P 1 0 1 0*R 1 1 0 0 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_000000 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 0 0 0 0 0 0 =
      D*P 0 1 0 0*R 0 0 1 0+P 0 0 0 0*R 0 0 0 0-rho*P 0 0 0 0*R 0 0 0 0-rho*A*P 0 0 1 0*R 0 1 0 0 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_101101 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 1 0 1 1 0 1 =
      B*C*P 1 0 1 0*R 1 1 0 0-rho*B*C*P 0 1 0 1*R 0 0 1 1 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_101100 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 1 0 1 1 0 0 =
      B*P 0 0 1 0*R 1 1 0 0-rho*B*C*P 0 1 0 1*R 0 0 0 1 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_101001 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 1 0 1 0 0 1 =
      C*P 1 0 1 0*R 0 1 0 0-rho*B*C*P 0 0 0 1*R 0 0 1 1 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

theorem full_boundary_101000 {K : Type*} [CommRing K]
    (A B C D rho : K) (P R : Weight Bit K) :
    residual P (Paper.FullBinary.hardSquare A B C D) R rho 1 0 1 0 0 0 =
      P 0 0 1 0*R 0 1 0 0+D*P 0 1 1 0*R 0 1 1 0-rho*B*C*P 0 0 0 1*R 0 0 0 1 := by
  simp [residual,Fin.sum_univ_two,Paper.FullBinary.hardSquare,binary,faceIndex,pureFace]
  all_goals ring

/-- Exact count of hard-core occupancy masks on finite cyclic tori.
This is the executable enumeration, not a new assumption about fibre counts. -/
def torusMaskBit (L m i j : ℕ) : ℕ :=
  (m / 2^((i%L)*L+(j%L)))%2

def torusMaskOK (L m : ℕ) : Bool :=
  (List.range L).all (fun i => (List.range L).all (fun j =>
    torusMaskBit L m i j * torusMaskBit L m (i+1) j == 0 &&
    torusMaskBit L m i j * torusMaskBit L m i (j+1) == 0))

def torusMaskCount (L : ℕ) : ℕ :=
  ((List.range (2^(L*L))).filter (torusMaskOK L)).length

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem torusMaskCount2 : torusMaskCount 2 = 7 := by decide

/-- Compute T4 through 4 valid cyclic rows rather than scanning 65536 masks. -/
def torusRows4Count : ℕ :=
  ((List.range 7).flatMap fun i =>
    (List.range 7).flatMap fun j =>
      (List.range 7).flatMap fun k =>
        (List.range 7).filter fun l =>
          Paper.Transfer.binaryRankOK 4 i j && Paper.Transfer.binaryRankOK 4 j k &&
          Paper.Transfer.binaryRankOK 4 k l && Paper.Transfer.binaryRankOK 4 l i).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem torusRows4Count_exact : torusRows4Count = 743 := by decide

/-- Critical hard-hexagon activity from the normalized RSOS algebraic
weights, assuming the golden ratio and its square root. The trigonometric
identification of the RSOS parameters is in `OriginalChecksBridges`. -/
theorem critical_rsos_algebra (phi r : ℝ) (hphi : phi^2=phi+1)
    (hr : r^2=phi) (hr0 : r ≠ 0) :
    phi-phi=0 ∧ (phi-1)*1=(-1/r)*(-1/r) ∧
      phi * (-1/r) * (-1/r) * phi / (phi-1)^4 = phi^5 := by
  have hprod : phi*(phi-1)=1 := by linear_combination hphi
  have hden : phi-1 ≠ 0 := by
    intro h
    rw [h,mul_zero] at hprod
    norm_num at hprod
  constructor
  · ring
  constructor
  · field_simp [hr0]
    nlinarith [hprod,hr]
  · have hp : (phi-1)^4*phi^4=1 := by
      calc
        (phi-1)^4*phi^4 = (phi*(phi-1))^4 := by ring
        _ = 1 := by rw [hprod,one_pow]
    field_simp [hr0,hden]
    rw [hr]
    linear_combination -phi^2*hp

end Paper.OriginalChecks
