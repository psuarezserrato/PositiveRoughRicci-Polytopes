-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v7_radialBiLipLower_div_pos, tier: T0, attempt: 2, spec: v7_w1_t0_spec.lean)
theorem v7_radialBiLipLower_div_pos {r_in ρ : ℝ} (hr : 0 < r_in) (hρ : 0 < ρ) :
    0 < r_in / ρ :=
  by
  apply div_pos hr hρ
