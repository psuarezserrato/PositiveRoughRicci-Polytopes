-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.four_mul_radius_add_pos, tier: T0, attempt: 1, spec: PolarMidsphereAndBalancing.lean)
theorem four_mul_radius_add_pos {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) :
    0 < 4 * r + ε :=
  by
  linarith
