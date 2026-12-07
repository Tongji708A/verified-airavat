# Verified Airavat Mandatory Access Control + Differential Privacy MapReduce in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-airavat/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-airavat/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Airavat: Security and Privacy for MapReduce* by Indrajit Roy, Srinath T. V. Setty, Ann Kilzer, Vitaly Shmatikov, and Emmett Witchel (7th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2010, pp. 297–312), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Airavat** (14 machine-checked declarations across 4 modules, kernel trust level 0):

- **Mapper-Agnostic Sensitivity Bound `Δ ≤ m * (U - L)` (`ClampedMapperSensitivity.lean`)**: Proves clamping `clamp(L, U, v)` ensures `|clamp(v) - L| ≤ U - L` (`or |clamp(v_1) - clamp(v_2)| ≤ U - L`) for ANY arbitrary black-box function `f`.
- **Mandatory Taint Confinement Until Trusted DP Declassification (`MandatoryTaintDeclassification.lean`)**: Proves no untainted sink receives high-taint data unless `declassifiedByTrustedReducer = true` and `budgetSpent ≤ budgetCap`.
- **Stateless Record-Isolation Invariant (`SplitKeyDeterminismGuard.lean`)**: Proves pure record-wise `map` differs on neighboring datasets `D, D'` in at most `1` record's `m` clamped emissions.
- **Unclamped `10^9` Signal Spike & Stateful Static-Latch `N×` Sensitivity Bypass Counterexamples (`AiravatSoundnessExtractor.lean`)**: Machine-checks both Trojan-mapper exfiltration attacks defeated by Airavat's range clamping + JVM static-field ban.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Airavat's NSDI'10 key architectural trick (`achieving differential privacy EVEN WHEN THE MAPPER CODE IS WRITTEN BY THE UNTRUSTED ADVERSARY!`!): because an untrusted mapper cannot be verified to have sensitivity `1`, Airavat forces the data provider to declare `[L, U]` and `m` max outputs per record, and **clamps every mapper output into `[L, U]` inside the trusted reducer framework**, guaranteeing exact `L_1` sensitivity `Δ = m * (U - L)` regardless of malicious mapper logic! | `clampRange_within_bounds`, `any_two_untrusted_mapper_outputs_differ_by_at_most_U_minus_L`, `m_emissions_cap_record_l1_sensitivity_at_m_times_span` | [`ClampedMapperSensitivity.lean`](VerifiedAiravat/ClampedMapperSensitivity.lean) |
| Airavat's SELinux + JVM mandatory access control (`MAC`) lattice: proving tainted intermediate key-value files can **never** reach network sockets or untainted disk outputs except by passing through Airavat's trusted DP Laplace-noise declassifier (`blocking Trojan mappers from writing raw records directly to HDFS!`). | `trojan_mapper_direct_hdfs_or_socket_write_blocked`, `trusted_dp_reducer_blocked_when_privacy_budget_exhausted`, `taint_never_downgrades_across_untrusted_map_join`, `accepted_tainted_export_implies_trusted_reducer_and_valid_budget` | [`MandatoryTaintDeclassification.lean`](VerifiedAiravat/MandatoryTaintDeclassification.lean) |
| Why Airavat restricts untrusted mappers to deterministic pure functions over single input records (preventing cross-record state accumulation where Record 1 stashes Alice's secret into static JVM variables to modulate Record 2..1000!). | `clampRange_within_bounds`, `pure_record_map_changes_only_edited_record_contribution`, `pure_clamped_reducer_sum_neighbor_sensitivity`, `insertion_neighbor_with_default_L_shifts_by_at_most_U_minus_L` | [`SplitKeyDeterminismGuard.lean`](VerifiedAiravat/SplitKeyDeterminismGuard.lean) |
| TWO NSDI'10 counterexamples: (1) **Unclamped Untrusted Trojan Mapper (`If Alice's Record Satisfies `SSN == target`, Emit `+1,000,000,000`, Else `0` — Completely Piercing `Lap(1/ε)` Noise With `100%` Confidence!`)**, and (2) **Stateful Static-Variable Mapper Cross-Record Amplification (`1` Record Latches Static Flag Causing All `N` Subsequent Records to Emit `U`, Multiplying Sensitivity from `U - L` to `N * (U - L)`!)**. | `unclamped_trojan_mapper_pierces_any_fixed_laplace_scale`, `stateful_static_latch_multiplies_clamped_sensitivity_by_N`, `clamped_stateless_airavat_caps_both_attacks_at_1` | [`AiravatSoundnessExtractor.lean`](VerifiedAiravat/AiravatSoundnessExtractor.lean) |

Total machine-checked declarations audited: **14** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How Airavat Runs Untrusted Black-Box Java Bytecode Without Static Sensitivity Analysis ([`ClampedMapperSensitivity.lean`](VerifiedAiravat/ClampedMapperSensitivity.lean))**:
   - **Open Problem During Verification**: Computing the Lipschitz sensitivity of arbitrary Turing-complete Java mappers is undecidable!
   - **Our Solution**: Airavat decouples *correctness* from *privacy*: if the analyst writes a buggy or malicious mapper, clamping its `m` outputs to `[L, U]` (`padding missing keys with `L``) may distort utility, **but mathematically caps `L_1` sensitivity at `m(U - L)` unconditionally**!
2. **Why JVM Static Mutables Break Differential Privacy Even With Output Clamping ([`AiravatSoundnessExtractor.lean`](VerifiedAiravat/AiravatSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Output clamping limits *each* `map(r_i)` call to `[L, U]`. Why isn't that enough?
   - **Our Solution**: If `map(r_1)` sets `static boolean sawAlice = true`, then `map(r_2) ... map(r_N)` ALL flip from `L` to `U`, amplifying `1` record's impact to `N(U - L)`! Airavat's modified JVM forbids mutable static state across `map` invocations!

## Scope

This repository mechanizes Airavat's black-box mapper range-clamping sensitivity bound `m(U - L)`, MAC taint-to-DP-declassifier confinement, stateless per-record isolation, and unclamped/stateful Trojan-mapper counterexamples.

## Axiom Audit

[`VerifiedAiravat/Audit/Axioms.lean`](VerifiedAiravat/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedAiravat/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_airavat,
  author       = {Xu, Hao},
  title        = {{Verified Airavat}: A {Lean~4} Formalization of Clamped-Range Mapper Sensitivity Bounding (`[min, max]` Enforced Outside Untrusted Mapper Code), SELinux Mandatory Information-Flow Taint Confinement Preventing Side-Channel Declassification Without DP Noise, and Unclamped Malicious-Mapper `10^9` Exfiltration Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-airavat}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Airavat: Security and Privacy for MapReduce* by Indrajit Roy, Srinath T. V. Setty, Ann Kilzer, Vitaly Shmatikov, and Emmett Witchel (7th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2010, pp. 297–312). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
