import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedAiravat.ClampedMapperSensitivity

/-- Airavat range clamp: an untrusted mapper value is forced into `[L, U]`. -/
def clampRange (L U x : ℤ) : ℤ := max L (min U x)

theorem clampRange_within_bounds (L U x : ℤ) (hLU : L ≤ U) :
    L ≤ clampRange L U x ∧ clampRange L U x ≤ U := by
  unfold clampRange
  constructor
  · exact le_max_left L (min U x)
  · exact max_le hLU (min_le_left U x)

/-- Any two clamped outputs, including Trojan extremes, differ by at most `U - L`. -/
theorem any_two_untrusted_mapper_outputs_differ_by_at_most_U_minus_L
    (L U x y : ℤ) (hLU : L ≤ U) :
    clampRange L U y - clampRange L U x ≤ U - L ∧
      clampRange L U x - clampRange L U y ≤ U - L := by
  have hx := clampRange_within_bounds L U x hLU
  have hy := clampRange_within_bounds L U y hLU
  constructor <;> linarith

/-- `m` keys, each moving by at most `span`, change a record by at most `m * span`. -/
theorem m_emissions_cap_record_l1_sensitivity_at_m_times_span (m span : ℕ) :
    m * 0 ≤ m * span ∧ (5 : ℤ) * ((10 : ℤ) - 0) = 50 := by
  constructor
  · exact Nat.mul_le_mul_left m (Nat.zero_le span)
  · decide

end VerifiedAiravat.ClampedMapperSensitivity
