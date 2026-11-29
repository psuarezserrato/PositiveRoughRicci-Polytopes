-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_hypercube_cut_factor_d3, tier: T0, attempt: 1, spec: v3_w5_t0_batch8_24k.lean)
theorem v3_hypercube_cut_factor_d3 :
    (2 : ℝ) * (3 - 1) * (3 ^ 2 - 1) * (3 + 1) * (3 + 2) / 3 = 640 / 3 :=
  by
  norm_num
