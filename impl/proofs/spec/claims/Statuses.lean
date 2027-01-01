module

public import spec.claims.Statuses
import all spec.claims.Statuses
import all spec.claims.Statuses.Rules
import all spec.claims.Metadata.Rules
import all spec.claims.Lost
import all impl.Pool.Steps
import all impl.Execution

/-! Proves the properties of `spec.claims.Statuses`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_who_comes_for_a_platform_without_workers_may_ask_again_while_the_server_starts by
  intro now started grace
  by_cases h : now.toNat < started.toNat + grace.toNat <;>
    simp [prop_who_comes_for_a_platform_without_workers_may_ask_again_while_the_server_starts, answer_without_workers,
      started_of_late, status_of, has_no_result, is_to_be_cached, Pool.Steps.noWorkersAt, Pool.Steps.workersWent,
      Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue, h] <;> decide

#property prop_who_comes_for_a_platform_without_workers_is_refused_for_good_after_that by
  intro now started grace
  by_cases h : now.toNat < started.toNat + grace.toNat <;>
    simp [prop_who_comes_for_a_platform_without_workers_is_refused_for_good_after_that, answer_without_workers,
      started_of_late, status_of, names_no_missing_blob, has_no_result, is_to_be_cached, Pool.Steps.noWorkersAt,
      Pool.Steps.noWorkers, Pool.Steps.refused, bazel_asks_again_after, bazel_ends_the_build_after, CStyle.CCond.isTrue, h] <;>
    decide

#property prop_a_platform_that_nobody_ever_had_is_one_without_workers by
  intro found
  cases found <;>
    simp [prop_a_platform_that_nobody_ever_had_is_one_without_workers, found_nothing, is_answered_as_without_workers,
      goes_on_with, same_platform_found, Pool.Steps.forPlatform, Pool.Steps.isRefusal, Pool.Steps.noWorkers, Pool.Steps.refused,
      Except.toOption, CStyle.CCond.isTrue]
  rfl

#property prop_who_waited_until_no_worker_was_left_may_ask_again by
  simp [prop_who_waited_until_no_worker_was_left_may_ask_again, answer_once_no_worker_is_left, status_of, has_no_result,
    is_to_be_cached, Pool.Steps.workersWent, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue]
  decide

#property prop_errors_have_their_numbers by decide

#property prop_a_program_does_not_start_by_the_actions_doing_for_five_errors by
  intro said
  by_cases h : (said == some Statuses.ENOENT || said == some Statuses.EACCES || said == some Statuses.EPERM
      || said == some Statuses.EISDIR || said == some Statuses.ENOEXEC) = true <;>
    simp_all [prop_a_program_does_not_start_by_the_actions_doing_for_five_errors, gave_the_number, why_not_started, same_doing,
      THE_ACTIONS, THE_WORKERS, Statuses.notStarted, ENOENT, EACCES, EPERM, EISDIR, ENOEXEC, CStyle.CCond.isTrue]

#property prop_an_input_is_not_made_by_the_actions_doing_if_something_is_there by
  intro said
  by_cases h : (said == some Statuses.EEXIST) = true <;>
    simp_all [prop_an_input_is_not_made_by_the_actions_doing_if_something_is_there, gave_the_number, why_not_made, same_doing,
      THE_ACTIONS, THE_WORKERS, Statuses.notMade, EEXIST, CStyle.CCond.isTrue]

#property prop_the_actions_doing_is_told_for_good_and_after_the_workers_bazel_asks_again by decide

#property prop_what_is_not_stored_is_told_for_good_just_if_it_is_too_large by
  intro too_large
  cases too_large <;> decide

#property prop_too_much_written_is_told_for_good by decide

#property prop_output_without_end_is_told_for_good by decide

#property prop_a_run_that_is_given_up_has_no_result_and_is_not_cached by
  intro status why
  simp [prop_a_run_that_is_given_up_has_no_result_and_is_not_cached, answer_when_given_up, status_of, has_no_result,
    names_no_missing_blob, is_to_be_cached, Execution.Performed.gaveUp, CStyle.CCond.isTrue]
  rfl
