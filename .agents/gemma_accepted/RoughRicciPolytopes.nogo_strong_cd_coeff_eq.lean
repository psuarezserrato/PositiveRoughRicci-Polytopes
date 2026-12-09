-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.nogo_strong_cd_coeff_eq, tier: T0, attempt: 2, spec: bonnet_myers_nogo_t0_spec.lean)
theorem nogo_strong_cd_coeff_eq {h R N' t : ℝ} (hh : 0 < h) (hR : 0 < R) (hN' : 0 < N') :
    2 * ((Real.pi / (3 * N')) * (3 * h ^ 6 / (16384 * Real.pi * R ^ 8)) * (2 * R) ^ 2) *
        t * (1 - t) =
      (h ^ 4 / (64 * R ^ 4)) * (h ^ 2 / (32 * R ^ 2 * N')) * t * (1 - t) :=
  by
  field_simp
  ring
