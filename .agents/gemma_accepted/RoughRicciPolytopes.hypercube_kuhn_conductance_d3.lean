-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.hypercube_kuhn_conductance_d3, tier: T0, attempt: 1, spec: wave3_5_t0_batch2.lean)
theorem hypercube_kuhn_conductance_d3 :
    ((3 : ℝ) - 1) * ((3 : ℝ) ^ 2 - 1) / (6 * (2 : ℝ) ^ (3 - 1)) = 2 / 3 :=
  by
  norm_num
