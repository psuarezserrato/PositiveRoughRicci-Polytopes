-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.roughConcentrationFn_le_exp_lambda, tier: T0, attempt: 1, spec: RoughRicciPolytopes.roughConcentrationFn_le_exp_lambda_spec.lean)
theorem roughConcentrationFn_le_exp_lambda (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference]
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hCurv : RoughLambdaCurvP2 M Λ h K) {r : ℝ}
    (hr : 2 * Λ * Real.sqrt (2 * Real.log 2 / K) + 4 * Λ * h ≤ r) :
    roughConcentrationFn M r ≤ Real.exp (-K * r ^ 2 / (8 * Λ ^ 2)) :=
  by
  refine csSup_le ?_ ?_
  · refine ⟨1 - (M.reference (Metric.thickening r Set.univ)).toReal,
      Set.univ, MeasurableSet.univ, ?_, rfl⟩
    rw [measure_univ, ENNReal.toReal_one]
    norm_num
  · rintro _ ⟨A, hA, hA2, rfl⟩
    exact thm_lambda_rough_concentration_gaussian M hΛ hh hK hCurv hA hA2 hr
