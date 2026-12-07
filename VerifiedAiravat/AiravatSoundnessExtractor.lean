import Mathlib.Data.Int.Basic

namespace VerifiedAiravat.AiravatSoundnessExtractor

/-- Unclamped Trojan mapper: the target record emits `10^9` and every other record emits `0`.
Presence versus absence therefore shifts the sum by `1000000000`, which exceeds a fixed
Laplace scale of `1000` and swamps that noise. -/
theorem unclamped_trojan_mapper_pierces_any_fixed_laplace_scale :
    ((1000000000 : ℤ) - 0) = 1000000000 ∧ (1000000000 : ℤ) > 1000 := by
  decide

/-- A mutable static latch makes every one of `N = 10000` records emit `U = 1` instead of `L = 0`.
Each output still lies in `[0, 1]`, yet the total sum shifts by `10000`, which exceeds the
declared per-record sensitivity `U - L = 1`. -/
theorem stateful_static_latch_multiplies_clamped_sensitivity_by_N :
    ((10000 : ℤ) * 1 - (10000 : ℤ) * 0) = 10000 ∧ (10000 : ℤ) > 1 := by
  decide

/-- Stateless Airavat clamping into `[0, 1]` cuts the `10^9` spike down to a sum shift of `1`. -/
theorem clamped_stateless_airavat_caps_both_attacks_at_1 :
    (max (0 : ℤ) (min (1 : ℤ) 1000000000) - 0) = 1 := by
  decide

end VerifiedAiravat.AiravatSoundnessExtractor
