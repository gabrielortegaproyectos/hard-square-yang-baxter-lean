import Paper.Sections.NearFullSupport

namespace Paper.NearFullSupport

open Paper.FaceEquation

/-- Equation (D.1): P in the branch with r2 = r3 = 0.
    The four free parameters are p0, r0, r1, r5. -/
def branchRP {K : Type*} [Field K] (A B C D p0 r0 r1 r5 : K) :
    BinaryWeights K :=
  ![p0, D * p0 * r0 / r1, C * p0 * r1 / r0,
    B * p0 * r5 / r0, B * C * p0 * r1 * r5 / r0 ^ 2,
    A * p0 * r0 / r5, A * D * p0 * r0 ^ 2 / (r1 * r5)]

def branchRR {K : Type*} [Field K] (r0 r1 r5 : K) : BinaryWeights K :=
  ![r0, r1, 0, 0, r0 ^ 3 / (r1 * r5), r5, r1 * r5 / r0]

/-- Equation (D.2): P in the branch with p2 = p3 = 0.
    The four free parameters are p0, p1, p5, r0. -/
def branchPP {K : Type*} [Field K] (p0 p1 p5 : K) : BinaryWeights K :=
  ![p0, p1, 0, 0, p0 ^ 3 / (p1 * p5), p5, p1 * p5 / p0]

def branchPR {K : Type*} [Field K] (A B C D p0 p1 p5 r0 : K) :
    BinaryWeights K :=
  ![r0, D * p0 * r0 / p1, C * p5 * r0 / p0,
    B * p1 * r0 / p0, B * C * p1 * p5 * r0 / p0 ^ 2,
    A * p0 * r0 / p5, A * D * p0 ^ 2 * r0 / (p1 * p5)]

set_option maxHeartbeats 2500000 in
/-- Universal converse of branch (D.1), for all nonzero free parameters:
    the full 64-boundary face Yang--Baxter equation holds. -/
theorem branchR_satisfies_fyb {K : Type*} [Field K]
    (A B C D p0 r0 r1 r5 : K)
    (hp0 : p0 ≠ 0) (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr5 : r5 ≠ 0) :
    FYB (binary (branchRP A B C D p0 r0 r1 r5))
        (binary (pureFace A B C D))
        (binary (branchRR r0 r1 r5)) 1 := by
  intro a b c d e f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;>
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace, branchRP, branchRR] <;>
    field_simp [hp0, hr0, hr1, hr5]

set_option maxHeartbeats 2500000 in
/-- Universal converse of branch (D.2), with the complete 64-boundary FYB. -/
theorem branchP_satisfies_fyb {K : Type*} [Field K]
    (A B C D p0 p1 p5 r0 : K)
    (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hp5 : p5 ≠ 0) (hr0 : r0 ≠ 0) :
    FYB (binary (branchPP p0 p1 p5))
        (binary (pureFace A B C D))
        (binary (branchPR A B C D p0 p1 p5 r0)) 1 := by
  intro a b c d e f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;>
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace, branchPP, branchPR] <;>
    field_simp [hp0, hp1, hp5, hr0]

end Paper.NearFullSupport
