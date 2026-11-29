-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v3_broom_vertices_ge_three, tier: T0, attempt: 1, spec: v3_w3_w5_t0_batch5_24k.lean)
theorem v3_broom_vertices_ge_three {q M : ℕ} (hq : 1 ≤ q) (hM : 1 ≤ M) :
    3 ≤ 2 * q + M :=
  by
  have hq_two : 2 ≤ 2 * q := by
    linarith
  have hM_plus_one : 1 ≤ M := hM
  have h_sum : 3 ≤ 2 * q + M := by
    linarith
  exact h_sum
