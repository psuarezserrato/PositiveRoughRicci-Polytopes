-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_antiprism_edges_pos, tier: T0, attempt: 1, spec: v3_w3_w5_t0_batch4.lean)
theorem v3_antiprism_edges_pos {L : ℝ} (hL : 3 ≤ L) : 0 < 9 * L - 6 :=
  by
  linarith
