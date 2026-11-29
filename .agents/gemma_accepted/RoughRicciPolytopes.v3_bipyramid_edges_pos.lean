-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_bipyramid_edges_pos, tier: T0, attempt: 1, spec: v3_w3_w5_t0_batch5_24k.lean)
theorem v3_bipyramid_edges_pos {q : ℕ} (hq : 3 ≤ q) : 9 ≤ 3 * q :=
  by
  have h1 : 3 ≤ q := hq
  linarith
