-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_ptrig_min_vertices, tier: T0, attempt: 1, spec: v3_w4_w5_t0_batch6_24k.lean)
theorem v3_ptrig_min_vertices {q : ℕ} (hq : 3 ≤ q) : 6 ≤ 2 * q :=
  by
  have h1 : 3 ≤ q := hq
  have h2 : 6 ≤ 2 * q := by
    linarith
  exact h2
