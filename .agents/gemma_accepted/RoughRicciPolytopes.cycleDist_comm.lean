-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.cycleDist_comm, tier: T0, attempt: 4, spec: m2_t0_spec.lean)
theorem cycleDist_comm (a b : ℕ) :
    min a b = min b a :=
  by
  rw [min_comm]
