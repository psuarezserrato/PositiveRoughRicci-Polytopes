-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_bipyramid_rw_gap_gt_half, tier: T0, attempt: 1, spec: v3_w3_w5_t0_batch3.lean)
theorem v3_bipyramid_rw_gap_gt_half {c : ℝ} (hc : c < 1) :
    (1 : ℝ) / 2 < 1 - (1 / 2) * c :=
  by
  linarith
