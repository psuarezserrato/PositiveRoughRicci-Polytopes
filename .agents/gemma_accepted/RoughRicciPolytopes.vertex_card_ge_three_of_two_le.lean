-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.vertex_card_ge_three_of_two_le, tier: T0, attempt: 1, spec: m2_t0_spec.lean)
theorem vertex_card_ge_three_of_two_le {N c : ℕ} (hN : 2 ≤ N) (hc : N + 1 ≤ c) :
    3 ≤ c :=
  by
  have hN_plus_one : 3 ≤ N + 1 := by
    linarith
  have h_trans : 3 ≤ c := by
    linarith
  exact h_trans
