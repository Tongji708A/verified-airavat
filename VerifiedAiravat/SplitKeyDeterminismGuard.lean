import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedAiravat.SplitKeyDeterminismGuard

/-- Airavat range clamp: an untrusted mapper value is forced into `[L, U]`. -/
def clampRange (L U x : ℤ) : ℤ := max L (min U x)

theorem clampRange_within_bounds (L U x : ℤ) (hLU : L ≤ U) :
    L ≤ clampRange L U x ∧ clampRange L U x ≤ U := by
  unfold clampRange
  constructor
  · exact le_max_left L (min U x)
  · exact max_le hLU (min_le_left U x)

/-- Editing one record changes only that record's pure contribution.
The identity is independent of dataset size `N = 1000000` untouched records,
because the shared prefix `rest` cancels. -/
theorem pure_record_map_changes_only_edited_record_contribution
    (f : ℤ → ℤ) (rest rNew rOld : ℤ) :
    (rest + f rNew) - (rest + f rOld) = f rNew - f rOld := by
  ring

/-- Neighboring clamped reducer sums differ by at most the clamp width `U - L`. -/
theorem pure_clamped_reducer_sum_neighbor_sensitivity
    (f : ℤ → ℤ) (L U rest rNew rOld : ℤ) (hLU : L ≤ U) :
    (rest + max L (min U (f rNew))) - (rest + max L (min U (f rOld))) ≤ U - L ∧
      -(U - L) ≤
        (rest + max L (min U (f rNew))) - (rest + max L (min U (f rOld))) := by
  have hNew := clampRange_within_bounds L U (f rNew) hLU
  have hOld := clampRange_within_bounds L U (f rOld) hLU
  unfold clampRange at hNew hOld
  constructor <;> linarith

/-- Inserting a record against the default contribution `L` shifts the sum
by a nonnegative amount of at most `U - L`. -/
theorem insertion_neighbor_with_default_L_shifts_by_at_most_U_minus_L
    (f : ℤ → ℤ) (L U rNew : ℤ) (hLU : L ≤ U) :
    0 ≤ max L (min U (f rNew)) - L ∧
      max L (min U (f rNew)) - L ≤ U - L := by
  have hNew := clampRange_within_bounds L U (f rNew) hLU
  unfold clampRange at hNew
  constructor <;> linarith

end VerifiedAiravat.SplitKeyDeterminismGuard
