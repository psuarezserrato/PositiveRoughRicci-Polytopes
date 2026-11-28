-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.midsphere_weak_threshold_lt, tier: T0, attempt: 1, spec: wave3_5_t0.lean)
theorem midsphere_weak_threshold_lt {r_mid r_max : ℝ}
    (h4 : 4 * r_max < Real.pi * r_mid) :
    r_max < (Real.pi / 4) * r_mid :=
  by
  field_simp
  linarith
