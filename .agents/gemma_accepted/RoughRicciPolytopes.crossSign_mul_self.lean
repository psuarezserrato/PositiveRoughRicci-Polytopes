-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.crossSign_mul_self, tier: T0, attempt: 5, spec: v3_w5_t0.lean)
theorem crossSign_mul_self (b : Bool) : crossSign b * crossSign b = 1 :=
  by
      cases b
      · rw [crossSign]
        simp
      · rw [crossSign]
        simp
