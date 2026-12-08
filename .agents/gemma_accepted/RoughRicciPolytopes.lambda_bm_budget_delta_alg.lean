-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.lambda_bm_budget_delta_alg, tier: T0, attempt: 1, spec: RoughRicciPolytopes.lambda_bm_budget_delta_alg_spec.lean)
theorem lambda_bm_budget_delta_alg {t W₀ W₁ W σ δ : ℝ}
    (hs : (1 - t) * W₀ ^ 2 + t * W₁ ^ 2 ≤ t * (1 - t) * W ^ 2 + σ ^ 2) :
    (1 - t) * (W₀ ^ 2 + δ) + t * (W₁ ^ 2 + δ) - t * (1 - t) * W ^ 2 ≤ σ ^ 2 + δ :=
  by
  nlinarith
