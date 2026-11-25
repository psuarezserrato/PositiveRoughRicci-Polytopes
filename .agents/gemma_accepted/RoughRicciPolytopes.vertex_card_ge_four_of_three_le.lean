-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.vertex_card_ge_four_of_three_le, tier: T0, attempt: 1, spec: PlanarThreeConnected.lean)
theorem vertex_card_ge_four_of_three_le {N c : ℕ} (hN : 3 ≤ N) (hc : N + 1 ≤ c) :
    4 ≤ c :=
  by
  have h_plus : 4 ≤ N + 1 := by
    linarith
  have h_trans : 4 ≤ c := by
    linarith
  exact h_trans
