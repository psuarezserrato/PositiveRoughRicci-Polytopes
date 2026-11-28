-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.realization_similarity_ratio_cancel, tier: T0, attempt: 1, spec: wave3_5_t0.lean)
theorem realization_similarity_ratio_cancel {s R D : ℝ}
    (hs : 0 < s) (hD : 0 < D) :
    (s * R) / (s * D) = R / D :=
  by
  field_simp
