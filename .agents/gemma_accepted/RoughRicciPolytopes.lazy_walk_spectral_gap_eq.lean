-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.lazy_walk_spectral_gap_eq, tier: T0, attempt: 1, spec: wave3_5_t0.lean)
theorem lazy_walk_spectral_gap_eq (lam : ℝ) :
    1 - ((1 / 2 : ℝ) + (1 / 2 : ℝ) * lam) = (1 / 2 : ℝ) * (1 - lam) :=
  by
  field_simp
  ring
