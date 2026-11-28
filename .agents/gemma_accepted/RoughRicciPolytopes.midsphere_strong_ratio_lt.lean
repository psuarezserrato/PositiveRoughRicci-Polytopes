-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.midsphere_strong_ratio_lt, tier: T0, attempt: 2, spec: wave3_5_t0_batch2.lean)
theorem midsphere_strong_ratio_lt {r_mid r_max : ℝ}
    (hmid : 0 < r_mid) (h8 : 8 * r_max < Real.pi * r_mid) :
    r_max / r_mid < Real.pi / 8 :=
  by
  field_simp [hmid]
  linarith [h8]
