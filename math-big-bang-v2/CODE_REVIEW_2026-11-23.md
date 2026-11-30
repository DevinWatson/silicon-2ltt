# math-big-bang-v2 code review

Reviewed November 23, 2026. The two highest-priority findings affect what a checked P versus NP statement means and which run can claim a certificate.

## P1 · The machine model permits unbounded work in one transition

The P versus NP encoding represents a machine as a function of type `Nat → Nat → Nat → Nat`. The stepper counts each transition as one step. It enforces neither the declared number of states nor a finite tape alphabet. A machine can therefore encode the input prefix in its state and evaluate an arbitrarily expensive predicate on reaching the blank, all within `n + 1` counted steps. A checker can accept the generated statement even though its complexity classes differ from standard P and NP. [Machine definition](hunts_r3/foundations/spec_p_ne_np_v2.py#L439-L445) · [Transition application](hunts_r3/foundations/spec_p_ne_np_v2.py#L524-L536)

**Suggested fix.** Represent the machine with a finite transition table and enforce bounds on state and symbol indices for every transition.

## P1 · A run can receive credit for another run’s certificates

The orchestrator stores harvester receipts per run but reuses a single certificate-summary path for each hunt. The merge checks batch counts without checking run or batch identity. In a temporary fixture, the current run and a previous run each had one batch. The merger returned `PASS` and credited all seven certificates from the previous summary to the current run. [Round 3 summary and receipt paths](hunts_r3/run_r3_hunt.py#L245-L246)

**Suggested fix.** Store certifier summaries per run, record which batches they cover, and verify both identities against the harvester receipt before adding certificates to the total.

## P2 · Retained queue files are counted again on every poll

With `--keep-processed`, a verified `.r2q` file stays in the directory scanned for pending work. Polling one valid file twice raised `batches_verified` to two. The same behavior prevents a clean shutdown because the drain loop waits for a poll that processes zero files. [Queue handling](hunts_r3/tensor_f2/cert_r3_f2.py#L685-L688) · [Shutdown drain](hunts_r3/tensor_f2/cert_r3_f2.py#L837-L844)

**Suggested fix.** Retain processed files in an archive outside the pending scan, or persist acknowledged batch IDs and use them for both polling and pending counts.

## P2 · A malformed BLAKE3 vector manifest passes Tier 4

The verifier checks the required input lengths only when the manifest contains a `cases` list. Supplying an empty JSON object in memory made the Phase 1A Tier 4 check report zero vectors verified and zero violations. [BLAKE3 vector checks](verify_v3.py#L2478-L2502)

**Suggested fix.** Validate the manifest shape before iterating over cases. Report a violation if the verifier cannot check every required input length.

## Verification scope

| Check | Observed result |
| --- | --- |
| Rust kernel tests | 145 passed. One budget test was ignored in debug mode. |
| Rust cubical library tests | 3 passed. |
| Verifier self-test | All 23 canaries were rejected. |

The review covered source inspection and CPU behavior. GPU campaigns and full end-to-end certificate replay were outside its scope.
