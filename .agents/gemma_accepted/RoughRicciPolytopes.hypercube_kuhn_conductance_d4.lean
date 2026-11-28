-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.hypercube_kuhn_conductance_d4, tier: T0, attempt: 1, spec: wave3_5_t0_batch2.lean)
theorem hypercube_kuhn_conductance_d4 :
    ((4 : ℝ) - 1) * ((4 : ℝ) ^ 2 - 1) / (6 * (2 : ℝ) ^ (4 - 1)) = 15 / 16 :=
  by
  norm_num
