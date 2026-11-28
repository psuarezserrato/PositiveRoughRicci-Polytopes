-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.cheeger_mixing_gap_half, tier: T0, attempt: 1, spec: wave3_5_t0_batch2.lean)
theorem cheeger_mixing_gap_half (g : ℝ) :
    1 - (1 - g / 2) = g / 2 :=
  by
  field_simp
  ring
