-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.bm_gap_pos, tier: T0, attempt: 1, spec: RoughBonnetMyers.lean)
theorem bm_gap_pos {d B h : ℝ} (hlt : B + h < d) :
    0 < (d - (B + h)) / 4 :=
  by
  linarith
