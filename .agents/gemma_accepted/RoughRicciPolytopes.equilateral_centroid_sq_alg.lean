-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.equilateral_centroid_sq_alg, tier: T0, attempt: 1, spec: m2_part2_t0_spec.lean)
theorem equilateral_centroid_sq_alg {L : ℝ} :
    ((1 / 3 : ℝ) ^ 2) * (L ^ 2 + L ^ 2 + L ^ 2) = L ^ 2 / 3 :=
  by
  norm_cast
  field_simp
  ring
