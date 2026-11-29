-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_sharp_calib_weak_quarter_le, tier: T0, attempt: 1, spec: v3_w3_w5_t0_24k.lean)
theorem v3_sharp_calib_weak_quarter_le {D h : ℝ} (hh : D / 4 ≤ h) :
    0 ≤ h - D / 4 :=
  by
  linarith
