-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.midsphere_curv_pos, tier: T0, attempt: 1, spec: PolarMidsphereAndBalancing.lean)
theorem midsphere_curv_pos {r : ℝ} (hr : 0 < r) :
    0 < 1 / r ^ 2 :=
  by
  field_simp [hr]
  linarith
