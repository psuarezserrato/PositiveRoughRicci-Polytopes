-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.jung_factor_sq_le_half, tier: T0, attempt: 1, spec: m2_part2_t0_spec.lean)
theorem jung_factor_sq_le_half {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ 1 / 2 :=
  by
  field
  linarith
