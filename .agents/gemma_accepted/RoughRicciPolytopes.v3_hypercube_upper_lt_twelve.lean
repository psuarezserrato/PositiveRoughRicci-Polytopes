-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_hypercube_upper_lt_twelve, tier: T0, attempt: 3, spec: v3_w4_w5_t0_batch6_24k.lean)
theorem v3_hypercube_upper_lt_twelve {d : ℝ} (hd : 3 ≤ d) :
    12 * (d - 1) / (d + 2) < 12 :=
  by
  field_simp
  linarith
