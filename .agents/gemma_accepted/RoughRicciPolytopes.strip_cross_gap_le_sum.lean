-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.strip_cross_gap_le_sum, tier: T0, attempt: 1, spec: m2_t0_spec.lean)
theorem strip_cross_gap_le_sum {dG dX r f1 f2 : ℝ}
    (hG : 3 / 2 ≤ dG) (hX : dX ≤ r) (htri : dG ≤ f1 + dX + f2) :
    3 / 2 - r ≤ f1 + f2 :=
  by
  linarith
