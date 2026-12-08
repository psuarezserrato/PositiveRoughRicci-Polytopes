-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.thetaLambda_mono_lambda_h_of_neg, tier: T0, attempt: 2, spec: RoughRicciPolytopes.thetaLambda_mono_lambda_h_of_neg_spec.lean)
theorem thetaLambda_mono_lambda_h_of_neg {K Λ₁ Λ₂ h₁ h₂ θ : ℝ}
    (hK : K < 0) (hΛ : Λ₁ ≤ Λ₂) (hh : h₁ ≤ h₂) (hθ : 0 ≤ θ) :
    thetaLambda K Λ₁ h₁ θ ≤ thetaLambda K Λ₂ h₂ θ :=
  by
  simp only [thetaLambda_of_neg hK]
  have h1 : Λ₁ * θ ≤ Λ₂ * θ := mul_le_mul_of_nonneg_right hΛ hθ
  have h2 : h₁ ≤ h₂ := hh
  linarith
