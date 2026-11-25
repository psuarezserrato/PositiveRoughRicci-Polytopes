-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.radius_le_quarter_four_mul_add, tier: T0, attempt: 1, spec: PolarMidsphereAndBalancing.lean)
theorem radius_le_quarter_four_mul_add {r ε : ℝ} (hε : 0 ≤ ε) :
    r ≤ (4 * r + ε) / 4 :=
  by
  linarith
