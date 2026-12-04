import Paper.Sections.TransferMatrices

namespace Paper.Transfer

/-! Exact nonzero minors of the eight transverse logarithmic columns at
M=8 and the five rational activities of Proposition 4.2. Each row is
multiplied by denominator^8 and divided by its integer gcd. The identification
with the derivative of `staggeredTransfer` is in `A4ActualRank8`. -/

set_option maxHeartbeats 2000000 in
theorem a4_rank8_2_1 (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ)
    (h0 : (1 : ℂ) * x0 + (-1 : ℂ) * x2 = 0)
    (h1 : (1 : ℂ) * x4 + (-1 : ℂ) * x6 = 0)
    (h2 : (-1 : ℂ) * x0 + (1 : ℂ) * x6 = 0)
    (h3 : (-1 : ℂ) * x2 + (2 : ℂ) * x3 + (2 : ℂ) * x5 = 0)
    (h4 : (2 : ℂ) * x1 + (-1 : ℂ) * x6 + (2 : ℂ) * x7 = 0)
    (h5 : (-1 : ℂ) * x0 + (-2 : ℂ) * x3 + (1 : ℂ) * x6 + (2 : ℂ) * x7 = 0)
    (h6 : (7 : ℂ) * x0 + (-7 : ℂ) * x2 + (3 : ℂ) * x4 + (-2 : ℂ) * x5 + (-3 : ℂ) * x6 = 0)
    (h7 : (9 : ℂ) * x0 + (-5 : ℂ) * x2 + (-2 : ℂ) * x3 + (3 : ℂ) * x4 + (-3 : ℂ) * x6 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have hd : (-48 : ℂ) ≠ 0 := by norm_num
  have e0 : (-48 : ℂ) * x0 = 0 := by
    linear_combination (208 : ℂ) * h0 + (96 : ℂ) * h1 + (-16 : ℂ) * h3 + (-16 : ℂ) * h6 + (-16 : ℂ) * h7
  have e1 : (-48 : ℂ) * x1 = 0 := by
    linear_combination (-192 : ℂ) * h0 + (-72 : ℂ) * h1 + (-48 : ℂ) * h2 + (24 : ℂ) * h3 + (-24 : ℂ) * h4 + (24 : ℂ) * h5 + (24 : ℂ) * h6
  have e2 : (-48 : ℂ) * x2 = 0 := by
    linear_combination (256 : ℂ) * h0 + (96 : ℂ) * h1 + (-16 : ℂ) * h3 + (-16 : ℂ) * h6 + (-16 : ℂ) * h7
  have e3 : (-48 : ℂ) * x3 = 0 := by
    linear_combination (296 : ℂ) * h0 + (120 : ℂ) * h1 + (-32 : ℂ) * h3 + (-32 : ℂ) * h6 + (-8 : ℂ) * h7
  have e4 : (-48 : ℂ) * x4 = 0 := by
    linear_combination (208 : ℂ) * h0 + (48 : ℂ) * h1 + (-48 : ℂ) * h2 + (-16 : ℂ) * h3 + (-16 : ℂ) * h6 + (-16 : ℂ) * h7
  have e5 : (-48 : ℂ) * x5 = 0 := by
    linear_combination (-168 : ℂ) * h0 + (-72 : ℂ) * h1 + (24 : ℂ) * h6
  have e6 : (-48 : ℂ) * x6 = 0 := by
    linear_combination (208 : ℂ) * h0 + (96 : ℂ) * h1 + (-48 : ℂ) * h2 + (-16 : ℂ) * h3 + (-16 : ℂ) * h6 + (-16 : ℂ) * h7
  have e7 : (-48 : ℂ) * x7 = 0 := by
    linear_combination (296 : ℂ) * h0 + (120 : ℂ) * h1 + (24 : ℂ) * h2 + (-32 : ℂ) * h3 + (-24 : ℂ) * h5 + (-32 : ℂ) * h6 + (-8 : ℂ) * h7
  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd, (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd, (mul_eq_zero.mp e4).resolve_left hd, (mul_eq_zero.mp e5).resolve_left hd, (mul_eq_zero.mp e6).resolve_left hd, (mul_eq_zero.mp e7).resolve_left hd⟩

set_option maxHeartbeats 2000000 in
theorem a4_rank8_neg1_1 (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ)
    (h0 : (1 : ℂ) * x2 + (-1 : ℂ) * x4 = 0)
    (h1 : (1 : ℂ) * x0 + (-1 : ℂ) * x2 = 0)
    (h2 : (-1 : ℂ) * x0 + (1 : ℂ) * x6 = 0)
    (h3 : (2 : ℂ) * x2 + (-1 : ℂ) * x3 = 0)
    (h4 : (2 : ℂ) * x6 + (-1 : ℂ) * x7 = 0)
    (h5 : (1 : ℂ) * x2 + (1 : ℂ) * x4 + (-1 : ℂ) * x6 = 0)
    (h6 : (-1 : ℂ) * x0 + (1 : ℂ) * x2 + (-1 : ℂ) * x5 = 0)
    (h7 : (-1 : ℂ) * x1 + (-1 : ℂ) * x4 + (1 : ℂ) * x6 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have hd : (1 : ℂ) ≠ 0 := by norm_num
  have e0 : (1 : ℂ) * x0 = 0 := by
    linear_combination (1 : ℂ) * h0 + (2 : ℂ) * h1 + (1 : ℂ) * h2 + (1 : ℂ) * h5
  have e1 : (1 : ℂ) * x1 = 0 := by
    linear_combination (1 : ℂ) * h0 + (1 : ℂ) * h1 + (1 : ℂ) * h2 + (-1 : ℂ) * h7
  have e2 : (1 : ℂ) * x2 = 0 := by
    linear_combination (1 : ℂ) * h0 + (1 : ℂ) * h1 + (1 : ℂ) * h2 + (1 : ℂ) * h5
  have e3 : (1 : ℂ) * x3 = 0 := by
    linear_combination (2 : ℂ) * h0 + (2 : ℂ) * h1 + (2 : ℂ) * h2 + (-1 : ℂ) * h3 + (2 : ℂ) * h5
  have e4 : (1 : ℂ) * x4 = 0 := by
    linear_combination (1 : ℂ) * h1 + (1 : ℂ) * h2 + (1 : ℂ) * h5
  have e5 : (1 : ℂ) * x5 = 0 := by
    linear_combination (-1 : ℂ) * h1 + (-1 : ℂ) * h6
  have e6 : (1 : ℂ) * x6 = 0 := by
    linear_combination (1 : ℂ) * h0 + (2 : ℂ) * h1 + (2 : ℂ) * h2 + (1 : ℂ) * h5
  have e7 : (1 : ℂ) * x7 = 0 := by
    linear_combination (2 : ℂ) * h0 + (4 : ℂ) * h1 + (4 : ℂ) * h2 + (-1 : ℂ) * h4 + (2 : ℂ) * h5
  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd, (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd, (mul_eq_zero.mp e4).resolve_left hd, (mul_eq_zero.mp e5).resolve_left hd, (mul_eq_zero.mp e6).resolve_left hd, (mul_eq_zero.mp e7).resolve_left hd⟩

set_option maxHeartbeats 2000000 in
theorem a4_rank8_1_3 (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ)
    (h0 : (-1 : ℂ) * x0 + (1 : ℂ) * x2 = 0)
    (h1 : (-1 : ℂ) * x4 + (1 : ℂ) * x6 = 0)
    (h2 : (-1 : ℂ) * x0 + (1 : ℂ) * x6 = 0)
    (h3 : (2 : ℂ) * x2 + (1 : ℂ) * x3 + (1 : ℂ) * x5 = 0)
    (h4 : (1 : ℂ) * x1 + (2 : ℂ) * x6 + (1 : ℂ) * x7 = 0)
    (h5 : (-3 : ℂ) * x0 + (-1 : ℂ) * x3 + (3 : ℂ) * x6 + (1 : ℂ) * x7 = 0)
    (h6 : (-13 : ℂ) * x0 + (13 : ℂ) * x2 + (2 : ℂ) * x5 + (6 : ℂ) * x6 + (2 : ℂ) * x7 = 0)
    (h7 : (-82 : ℂ) * x0 + (82 : ℂ) * x2 + (12 : ℂ) * x4 + (-3 : ℂ) * x5 + (-12 : ℂ) * x6 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have hd : (6 : ℂ) ≠ 0 := by norm_num
  have e0 : (6 : ℂ) * x0 = 0 := by
    linear_combination (-27 : ℂ) * h0 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (3 : ℂ) * h6
  have e1 : (6 : ℂ) * x1 = 0 := by
    linear_combination (176 : ℂ) * h0 + (-24 : ℂ) * h1 + (6 : ℂ) * h2 + (-6 : ℂ) * h3 + (6 : ℂ) * h4 + (-6 : ℂ) * h5 + (-2 : ℂ) * h7
  have e2 : (6 : ℂ) * x2 = 0 := by
    linear_combination (-21 : ℂ) * h0 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (3 : ℂ) * h6
  have e3 : (6 : ℂ) * x3 = 0 := by
    linear_combination (-122 : ℂ) * h0 + (24 : ℂ) * h1 + (18 : ℂ) * h3 + (12 : ℂ) * h5 + (-6 : ℂ) * h6 + (2 : ℂ) * h7
  have e4 : (6 : ℂ) * x4 = 0 := by
    linear_combination (-27 : ℂ) * h0 + (-6 : ℂ) * h1 + (6 : ℂ) * h2 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (3 : ℂ) * h6
  have e5 : (6 : ℂ) * x5 = 0 := by
    linear_combination (164 : ℂ) * h0 + (-24 : ℂ) * h1 + (-2 : ℂ) * h7
  have e6 : (6 : ℂ) * x6 = 0 := by
    linear_combination (-27 : ℂ) * h0 + (6 : ℂ) * h2 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (3 : ℂ) * h6
  have e7 : (6 : ℂ) * x7 = 0 := by
    linear_combination (-122 : ℂ) * h0 + (24 : ℂ) * h1 + (-18 : ℂ) * h2 + (18 : ℂ) * h3 + (18 : ℂ) * h5 + (-6 : ℂ) * h6 + (2 : ℂ) * h7
  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd, (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd, (mul_eq_zero.mp e4).resolve_left hd, (mul_eq_zero.mp e5).resolve_left hd, (mul_eq_zero.mp e6).resolve_left hd, (mul_eq_zero.mp e7).resolve_left hd⟩

set_option maxHeartbeats 2000000 in
theorem a4_rank8_neg1_4 (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ)
    (h0 : (-1 : ℂ) * x0 + (1 : ℂ) * x2 = 0)
    (h1 : (-1 : ℂ) * x4 + (1 : ℂ) * x6 = 0)
    (h2 : (-1 : ℂ) * x0 + (1 : ℂ) * x6 = 0)
    (h3 : (5 : ℂ) * x2 + (-1 : ℂ) * x3 + (-1 : ℂ) * x5 = 0)
    (h4 : (-1 : ℂ) * x1 + (5 : ℂ) * x6 + (-1 : ℂ) * x7 = 0)
    (h5 : (-4 : ℂ) * x0 + (1 : ℂ) * x3 + (4 : ℂ) * x6 + (-1 : ℂ) * x7 = 0)
    (h6 : (17 : ℂ) * x0 + (-11 : ℂ) * x2 + (3 : ℂ) * x5 + (-18 : ℂ) * x6 + (3 : ℂ) * x7 = 0)
    (h7 : (-29 : ℂ) * x0 + (29 : ℂ) * x2 + (-6 : ℂ) * x4 + (-2 : ℂ) * x5 + (6 : ℂ) * x6 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have hd : (-6 : ℂ) ≠ 0 := by norm_num
  have e0 : (-6 : ℂ) * x0 = 0 := by
    linear_combination (8 : ℂ) * h0 + (-12 : ℂ) * h2 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (-2 : ℂ) * h6
  have e1 : (-6 : ℂ) * x1 = 0 := by
    linear_combination (-57 : ℂ) * h0 + (-18 : ℂ) * h1 + (-6 : ℂ) * h2 + (-6 : ℂ) * h3 + (6 : ℂ) * h4 + (-6 : ℂ) * h5 + (3 : ℂ) * h7
  have e2 : (-6 : ℂ) * x2 = 0 := by
    linear_combination (2 : ℂ) * h0 + (-12 : ℂ) * h2 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (-2 : ℂ) * h6
  have e3 : (-6 : ℂ) * x3 = 0 := by
    linear_combination (97 : ℂ) * h0 + (18 : ℂ) * h1 + (-60 : ℂ) * h2 + (-24 : ℂ) * h3 + (-30 : ℂ) * h5 + (-10 : ℂ) * h6 + (-3 : ℂ) * h7
  have e4 : (-6 : ℂ) * x4 = 0 := by
    linear_combination (8 : ℂ) * h0 + (6 : ℂ) * h1 + (-18 : ℂ) * h2 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (-2 : ℂ) * h6
  have e5 : (-6 : ℂ) * x5 = 0 := by
    linear_combination (-87 : ℂ) * h0 + (-18 : ℂ) * h1 + (3 : ℂ) * h7
  have e6 : (-6 : ℂ) * x6 = 0 := by
    linear_combination (8 : ℂ) * h0 + (-18 : ℂ) * h2 + (-6 : ℂ) * h3 + (-6 : ℂ) * h5 + (-2 : ℂ) * h6
  have e7 : (-6 : ℂ) * x7 = 0 := by
    linear_combination (97 : ℂ) * h0 + (18 : ℂ) * h1 + (-84 : ℂ) * h2 + (-24 : ℂ) * h3 + (-24 : ℂ) * h5 + (-10 : ℂ) * h6 + (-3 : ℂ) * h7
  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd, (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd, (mul_eq_zero.mp e4).resolve_left hd, (mul_eq_zero.mp e5).resolve_left hd, (mul_eq_zero.mp e6).resolve_left hd, (mul_eq_zero.mp e7).resolve_left hd⟩

set_option maxHeartbeats 2000000 in
theorem a4_rank8_7_5 (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ)
    (h0 : (1 : ℂ) * x0 + (-1 : ℂ) * x2 = 0)
    (h1 : (1 : ℂ) * x4 + (-1 : ℂ) * x6 = 0)
    (h2 : (-1 : ℂ) * x0 + (1 : ℂ) * x6 = 0)
    (h3 : (-2 : ℂ) * x2 + (7 : ℂ) * x3 + (7 : ℂ) * x5 = 0)
    (h4 : (7 : ℂ) * x1 + (-2 : ℂ) * x6 + (7 : ℂ) * x7 = 0)
    (h5 : (-5 : ℂ) * x0 + (-7 : ℂ) * x3 + (5 : ℂ) * x6 + (7 : ℂ) * x7 = 0)
    (h6 : (-53 : ℂ) * x0 + (53 : ℂ) * x2 + (42 : ℂ) * x5 + (30 : ℂ) * x6 + (42 : ℂ) * x7 = 0)
    (h7 : (226 : ℂ) * x0 + (-226 : ℂ) * x2 + (420 : ℂ) * x4 + (-245 : ℂ) * x5 + (-420 : ℂ) * x6 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have hd : (3529470 : ℂ) ≠ 0 := by norm_num
  have e0 : (3529470 : ℂ) * x0 = 0 := by
    linear_combination (5462275 : ℂ) * h0 + (-504210 : ℂ) * h3 + (-504210 : ℂ) * h5 + (84035 : ℂ) * h6
  have e1 : (3529470 : ℂ) * x1 = 0 := by
    linear_combination (4264176 : ℂ) * h0 + (6050520 : ℂ) * h1 + (3529470 : ℂ) * h2 + (-504210 : ℂ) * h3 + (504210 : ℂ) * h4 + (-504210 : ℂ) * h5 + (-14406 : ℂ) * h7
  have e2 : (3529470 : ℂ) * x2 = 0 := by
    linear_combination (1932805 : ℂ) * h0 + (-504210 : ℂ) * h3 + (-504210 : ℂ) * h5 + (84035 : ℂ) * h6
  have e3 : (3529470 : ℂ) * x3 = 0 := by
    linear_combination (-2703526 : ℂ) * h0 + (-6050520 : ℂ) * h1 + (360150 : ℂ) * h3 + (-144060 : ℂ) * h5 + (24010 : ℂ) * h6 + (14406 : ℂ) * h7
  have e4 : (3529470 : ℂ) * x4 = 0 := by
    linear_combination (5462275 : ℂ) * h0 + (3529470 : ℂ) * h1 + (3529470 : ℂ) * h2 + (-504210 : ℂ) * h3 + (-504210 : ℂ) * h5 + (84035 : ℂ) * h6
  have e5 : (3529470 : ℂ) * x5 = 0 := by
    linear_combination (3255756 : ℂ) * h0 + (6050520 : ℂ) * h1 + (-14406 : ℂ) * h7
  have e6 : (3529470 : ℂ) * x6 = 0 := by
    linear_combination (5462275 : ℂ) * h0 + (3529470 : ℂ) * h2 + (-504210 : ℂ) * h3 + (-504210 : ℂ) * h5 + (84035 : ℂ) * h6
  have e7 : (3529470 : ℂ) * x7 = 0 := by
    linear_combination (-2703526 : ℂ) * h0 + (-6050520 : ℂ) * h1 + (-2521050 : ℂ) * h2 + (360150 : ℂ) * h3 + (360150 : ℂ) * h5 + (24010 : ℂ) * h6 + (14406 : ℂ) * h7
  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd, (mul_eq_zero.mp e2).resolve_left hd, (mul_eq_zero.mp e3).resolve_left hd, (mul_eq_zero.mp e4).resolve_left hd, (mul_eq_zero.mp e5).resolve_left hd, (mul_eq_zero.mp e6).resolve_left hd, (mul_eq_zero.mp e7).resolve_left hd⟩

end Paper.Transfer
