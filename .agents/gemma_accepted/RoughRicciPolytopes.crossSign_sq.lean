-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.crossSign_sq, tier: T0, attempt: 5, spec: v3_w5_t0.lean)
theorem crossSign_sq (b : Bool) : (crossSign b) ^ 2 = 1 :=
  by
      unfold crossSign
      simp
