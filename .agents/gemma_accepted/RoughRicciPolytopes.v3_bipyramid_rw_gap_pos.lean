-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_bipyramid_rw_gap_pos, tier: T0, attempt: 1, spec: v3_w4_w5_t0_batch6_24k.lean)
theorem v3_bipyramid_rw_gap_pos {c : ℝ} (hc : c ≤ 1) : (1 : ℝ) / 2 ≤ 1 - c / 2 :=
  by
  linarith
