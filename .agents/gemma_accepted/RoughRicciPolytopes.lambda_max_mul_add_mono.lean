-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.lambda_max_mul_add_mono, tier: T0, attempt: 1, spec: RoughRicciPolytopes.lambda_max_mul_add_mono_spec.lean)
theorem lambda_max_mul_add_mono {Λ₁ Λ₂ h₁ h₂ d : ℝ}
    (hΛ : Λ₁ ≤ Λ₂) (hh : h₁ ≤ h₂) (hd : 0 ≤ d) :
    max (Λ₁ * d + h₁) 0 ≤ max (Λ₂ * d + h₂) 0 :=
  by
  have hmul : Λ₁ * d ≤ Λ₂ * d := mul_le_mul_of_nonneg_right hΛ hd
  have hadd : Λ₁ * d + h₁ ≤ Λ₂ * d + h₂ := add_le_add hmul hh
  exact max_le_max_right 0 (by linarith)
