-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_sharp_calib_strong_half_le, tier: T0, attempt: 1, spec: v3_w3_w5_t0_24k.lean)
theorem v3_sharp_calib_strong_half_le {D h : ℝ} (hh : D / 2 ≤ h) :
    0 ≤ h - D / 2 :=
  by
  have h_sub : D / 2 ≤ h := hh
  linarith
