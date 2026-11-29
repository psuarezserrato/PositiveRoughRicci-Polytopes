-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.chart_energy_integrand_eq, tier: T0, attempt: 4, spec: spec_poin_t0.lean)
theorem chart_energy_integrand_eq (c ρ G lam U P : ℝ) :
    c * (ρ * (G - lam * (P * U))) = c * ρ * G + -lam * (c * ρ) * U * P :=
  by
  field_simp
  ring
