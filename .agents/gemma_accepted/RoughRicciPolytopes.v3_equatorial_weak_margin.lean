-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_equatorial_weak_margin, tier: T0, attempt: 5, spec: v3_w3_w5_t0_batch4.lean)
theorem v3_equatorial_weak_margin : (Real.pi : ℝ) / 7200 < Real.pi / 60 :=
  by
  field_simp
  norm_num
