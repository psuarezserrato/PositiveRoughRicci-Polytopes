-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.weak_bm_eps_pos, tier: T0, attempt: 1, spec: RoughRicciPolytopes.weak_bm_eps_pos_spec.lean)
theorem weak_bm_eps_pos {K Λ δ : ℝ} (hK : 0 < K) (hΛ : 0 < Λ) (hδ : 0 < δ) :
    0 < K * (δ / (2 * Λ * Real.pi)) ^ 2 :=
  by
  positivity
