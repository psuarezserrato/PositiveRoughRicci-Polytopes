-- Verified by gemma_loop.py (declaration: RoughRicciPolytopes.v7_midsphere_marton_threshold_alg, tier: T0, attempt: 2, spec: v7_w2_midsphere_consequences_t0.lean)
namespace RoughRicciPolytopes
theorem v7_midsphere_marton_threshold_alg {r_mid r_max g : ℝ} (hmid : 0 < r_mid)
    (hrat : r_max / r_mid < (Real.pi - g) / 8) :
    8 * r_max + r_mid * g < Real.pi * r_mid :=
  by
  field_simp [hmid] at hrat
  -- hrat is r_max < (Real.pi - g) * r_mid / 8
  -- We want to show 8 * r_max + r_mid * g < Real.pi * r_mid
  -- Multiply hrat by 8: 8 * r_max < (Real.pi - g) * r_mid
  -- Add r_mid * g: 8 * r_max + r_mid * g < Real.pi * r_mid - r_mid * g + r_mid * g
  -- 8 * r_max + r_mid * g < Real.pi * r_mid
  have h_mult : 8 * r_max < (Real.pi - g) * r_mid := by
    linarith [hrat]
  have h_add : (Real.pi - g) * r_mid + r_mid * g = Real.pi * r_mid := by
    ring
  linarith [h_mult, h_add]
end RoughRicciPolytopes
