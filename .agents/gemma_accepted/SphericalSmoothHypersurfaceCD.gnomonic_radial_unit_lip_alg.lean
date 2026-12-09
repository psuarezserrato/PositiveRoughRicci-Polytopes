-- Verified by gemma_loop.py (declaration: SphericalSmoothHypersurfaceCD.gnomonic_radial_unit_lip_alg, tier: T0, attempt: 2, spec: SphericalSmoothHypersurfaceCD.lean)
lemma gnomonic_radial_unit_lip_alg
    (n1 n2 ip : ℝ) (hn1 : 0 < n1) (hn2 : 0 < n2) :
    n1 * n2 * (2 - 2 * ip / (n1 * n2)) =
      (n1 ^ 2 + n2 ^ 2 - 2 * ip) - (n1 - n2) ^ 2 :=
  by
  field_simp
  ring
