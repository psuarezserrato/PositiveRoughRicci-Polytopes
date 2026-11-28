-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.boundary_rad_lip_pos, tier: T0, attempt: 3, spec: m2_part1_t0_spec.lean)
theorem boundary_rad_lip_pos {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    0 < Real.pi / r * (R ^ 2 / r + R) :=
  by
  positivity
