import T4v3Cert
import MultiReqMacOS
import QuotaCooldownPlant
import SlidingWindowU3
import MailboxFencing
import SpecBisim
import Track3ClosedLoop

#print axioms T4v3.sound
#print axioms T4v3.safety
#print axioms T4v3.average
#print axioms T4v3.worst_upper
#print axioms T4v3.worst_lower
#print axioms T4v3.bwc_upper
#print axioms T4v3.bwc_lower
#print axioms T4v3.bwc_dominates
#print axioms T4v3.dual_lower_bound
#print axioms T4v3.primal_dual_gap

#print axioms MultiReqMacOS.schemaB_certified
#print axioms MultiReqMacOS.schemaC_certified
#print axioms MultiReqMacOS.correlated_dual_certified
#print axioms MultiReqMacOS.schemaC_primal_dual_gap
#print axioms MultiReqMacOS.schemaC_dominates_schemaB_correlated
#print axioms MultiReqMacOS.schemaC_dominates_schemaB_zero_crash_bwc

#print axioms QuotaCooldownPlant.quota_0bit_remote_certified
#print axioms QuotaCooldownPlant.quota_0bit_fallback_certified
#print axioms QuotaCooldownPlant.quota_1bit_certified
#print axioms QuotaCooldownPlant.policy1Bit_beats_best_0bit_nominal
#print axioms QuotaCooldownPlant.quota_dual_certified
#print axioms QuotaCooldownPlant.quota_1bit_primal_dual_gap

#print axioms SlidingWindowU3.sliding_window_safe
#print axioms SlidingWindowU3.sliding_window_age_K_unsafe

#print axioms MailboxFencing.without_fencing_stale_overwrite_unsafe
#print axioms MailboxFencing.with_monotonic_fencing_no_stale_overwrite
#print axioms MailboxFencing.with_monotonic_fencing_safe
#print axioms MailboxFencing.fencing_blocks_stale_epoch_apply
#print axioms MailboxFencing.link_tombstone_single_winner
#print axioms MailboxFencing.link_receipt_never_overwritten

#print axioms SpecBisim.spec_started_never_retries
#print axioms SpecBisim.spec_transitions_strictly_increasing

#print axioms Track3ClosedLoop.closed_loop_preserve_ceiling
#print axioms Track3ClosedLoop.closed_loop_non_parity_preserve_half
#print axioms Track3ClosedLoop.closed_loop_sum_ceiling
#print axioms Track3ClosedLoop.closed_loop_trivial_collapse
#print axioms Track3ClosedLoop.closed_loop_pareto_attained
