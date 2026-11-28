-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.rough_scale_strong_sq_eq, tier: T0, attempt: 1, spec: wave3_5_t0.lean)
theorem rough_scale_strong_sq_eq (D R : ℝ) :
    8 * D * R = 2 * D * (4 * R) :=
  by
  field_simp
  ring
