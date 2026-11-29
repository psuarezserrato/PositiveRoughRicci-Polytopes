-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_hypercube_cut_factor_d4, tier: T0, attempt: 1, spec: v3_w5_t0_batch8_24k.lean)
theorem v3_hypercube_cut_factor_d4 :
    (2 : ℝ) * (4 - 1) * (4 ^ 2 - 1) * (4 + 1) * (4 + 2) / 3 = 900 :=
  by
  norm_num
