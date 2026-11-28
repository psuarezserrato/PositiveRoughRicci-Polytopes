-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.klee_minty_eps_gap_pos, tier: T0, attempt: 1, spec: wave3_5_t0_batch2.lean)
theorem klee_minty_eps_gap_pos {eps : ℝ} (heps : eps < 1 / 2) :
    0 < 1 - 2 * eps :=
  by
  field_simp
  linarith
