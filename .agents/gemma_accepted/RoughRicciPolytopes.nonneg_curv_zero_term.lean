-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.nonneg_curv_zero_term, tier: T0, attempt: 1, spec: m5_t0_spec.lean)
theorem nonneg_curv_zero_term (t d : ℝ) :
    (0 : ℝ) / 2 * t * (1 - t) * d ^ 2 = 0 :=
  by
  field_simp
  ring
