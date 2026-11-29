-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_antiprism_quad_denom_pos, tier: T0, attempt: 5, spec: v3_w3_w5_t0_24k.lean)
theorem v3_antiprism_quad_denom_pos (L : ℝ) (hL : 3 ≤ L) :
    0 < L ^ 2 - L + 2 :=
  by
  nlinarith
