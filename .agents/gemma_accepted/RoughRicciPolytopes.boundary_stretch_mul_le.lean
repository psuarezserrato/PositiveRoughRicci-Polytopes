-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.boundary_stretch_mul_le, tier: T0, attempt: 1, spec: m2_part1_t0_spec.lean)
theorem boundary_stretch_mul_le {d p lam : ℝ} (hd : 0 < d) (h : p / d ≤ lam) :
    p ≤ lam * d :=
  by
  have h1 : d > 0 := hd
  have h2 : p / d ≤ lam := h
  field_simp [h1] at h2
  linarith
