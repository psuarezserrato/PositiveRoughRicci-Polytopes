-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.voronoi_four_radius_le, tier: T0, attempt: 2, spec: DiscretizationStability.lean)
theorem voronoi_four_radius_le {R h : ℝ} (hRh : R ≤ h / 4) :
    2 * R + 2 * R ≤ h :=
  by
    linarith
