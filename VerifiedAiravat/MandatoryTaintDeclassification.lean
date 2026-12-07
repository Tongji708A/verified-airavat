import Mathlib.Data.Int.Basic

namespace VerifiedAiravat.MandatoryTaintDeclassification

/-- SELinux/JVM sink gate: tainted output leaves only through a trusted DP reducer inside budget. -/
def allowUntaintedWrite (taint : ℕ) (viaTrustedDPReducer : Bool) (spent cost cap : ℕ) : Bool :=
  (taint == 0) || (viaTrustedDPReducer && decide (spent + cost ≤ cap))

/-- A Trojan mapper cannot write tainted data straight to HDFS or a socket. -/
theorem trojan_mapper_direct_hdfs_or_socket_write_blocked (spent cost cap : ℕ) :
    allowUntaintedWrite 1 false spent cost cap = false :=
  rfl

/-- A trusted DP reducer is still refused once the remaining privacy budget is gone. -/
theorem trusted_dp_reducer_blocked_when_privacy_budget_exhausted
    (spent cost cap : ℕ) (h : cap < spent + cost) :
    allowUntaintedWrite 1 true spent cost cap = false := by
  have hnot : ¬ spent + cost ≤ cap := Nat.not_le_of_gt h
  simp [allowUntaintedWrite, hnot]

/-- Joining with an untrusted tainted value never lowers taint below `Sensitive`. -/
theorem taint_never_downgrades_across_untrusted_map_join (t : ℕ) :
    1 ≤ max 1 t ∧ 1 ≤ max t 1 := by
  constructor
  · have hmax : max 1 t = if 1 ≤ t then t else 1 := by simp [Nat.max_def]
    omega
  · have hmax : max t 1 = if t ≤ 1 then 1 else t := by simp [Nat.max_def]
    omega

/-- An accepted tainted export witnesses both a trusted reducer and a budget that still covers the cost. -/
theorem accepted_tainted_export_implies_trusted_reducer_and_valid_budget
    (via : Bool) (spent cost cap : ℕ)
    (h : allowUntaintedWrite 1 via spent cost cap = true) :
    via = true ∧ spent + cost ≤ cap := by
  cases via with
  | false => simp [allowUntaintedWrite] at h
  | true =>
    simp [allowUntaintedWrite] at h
    exact ⟨rfl, h⟩

end VerifiedAiravat.MandatoryTaintDeclassification
