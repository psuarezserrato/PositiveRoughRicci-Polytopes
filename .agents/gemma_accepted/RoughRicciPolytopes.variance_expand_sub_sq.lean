-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.variance_expand_sub_sq, tier: T0, attempt: 2, spec: pillar_b_t0_spec.lean)
theorem variance_expand_sub_sq {x m : ℝ} :
    (x - m) ^ 2 = x ^ 2 - 2 * m * x + m ^ 2 :=
  by
  ring
