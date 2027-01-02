module

public import spec.claims.Statuses
import all spec.claims.Statuses
import all spec.claims.Statuses.Rules
import all spec.claims.Metadata.Rules
import all spec.claims.Lost
import all impl.Pool.Steps
import all impl.Execution
public import impl.proofs.Pool
import all spec.claims.WhyNoWorker

/-! Proves the properties of `spec.claims.Statuses`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Statuses

public section

theorem answer_at (now started grace : Nat) : answer_without_workers now started grace = Pool.Steps.noWorkersAt now started grace :=
  Pool.Steps.atTime_refusal now started grace

#property prop_an_action_for_a_platform_without_workers_may_ask_again_while_the_server_starts by
  intro now started grace
  by_cases h : now < started + grace <;>
    simp [prop_an_action_for_a_platform_without_workers_may_ask_again_while_the_server_starts, answer_at,
      started_of_late, Lost.status_of, has_no_result, Lost.is_to_be_cached, Pool.Steps.noWorkersAt, Pool.Steps.workersWent,
      Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue, h] <;> decide

#property prop_an_action_for_a_platform_without_workers_is_refused_for_good_after_the_start by
  intro now started grace
  by_cases h : now < started + grace <;>
    simp [prop_an_action_for_a_platform_without_workers_is_refused_for_good_after_the_start, answer_at,
      started_of_late, Lost.status_of, Lost.names_no_missing_blob, has_no_result, Lost.is_to_be_cached, Pool.Steps.noWorkersAt,
      Pool.Steps.noWorkers, Pool.Steps.refused, bazel_asks_again_after, bazel_ends_build_after, CStyle.CCond.isTrue, h] <;>
    decide

#property prop_the_refusal_without_workers_is_about_workers_at_any_time by
  intro now started grace
  have : WhyNoWorker.is_about_workers (answer_without_workers now started grace) = true := by
    simp only [answer_at, Pool.Steps.noWorkersAt]
    split <;> decide
  simp [prop_the_refusal_without_workers_is_about_workers_at_any_time, this]

#property prop_only_the_refusal_without_workers_depends_on_the_time by
  intro now started grace answer
  cases h : is_refused_without_workers answer
  · have h1 : Pool.Steps.isRefusal Pool.Steps.noWorkers answer = false := h
    simp [prop_only_the_refusal_without_workers_depends_on_the_time, CStyle.CCond.isTrue, h, told_at, Pool.Steps.atTime_same _ _ _ _ h1,
      WhyNoWorker.is_same_answer, WhyNoWorker.is_same_but_for_words]
  · simp [prop_only_the_refusal_without_workers_depends_on_the_time, CStyle.CCond.isTrue, h]

#property prop_a_platform_that_nobody_ever_had_is_one_without_workers by
  intro found
  cases found <;>
    simp [prop_a_platform_that_nobody_ever_had_is_one_without_workers, found_nothing, is_answered_as_without_workers,
      goes_on_with, is_same_platform, Pool.Steps.forPlatform, Pool.Steps.isRefusal, Pool.Steps.noWorkers, Pool.Steps.refused,
      Except.toOption, CStyle.CCond.isTrue]
  rfl

#property prop_an_action_that_waited_until_no_worker_was_left_may_ask_again by
  simp [prop_an_action_that_waited_until_no_worker_was_left_may_ask_again, answer_once_no_worker_is_left, Lost.status_of, has_no_result,
    Lost.is_to_be_cached, Pool.Steps.workersWent, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue]
  decide


#property prop_a_program_does_not_start_by_the_actions_doing_for_five_errors by
  intro said
  by_cases h : (said == some ENOENT || said == some EACCES || said == some EPERM
      || said == some EISDIR || said == some ENOEXEC) = true <;>
    simp_all [prop_a_program_does_not_start_by_the_actions_doing_for_five_errors, gave_number, why_not_started, is_same_doing,
      THE_ACTIONS, THE_WORKERS, Statuses.notStarted, CStyle.CCond.isTrue]

#property prop_an_input_is_not_made_by_the_actions_doing_if_something_is_there by
  intro said
  by_cases h : (said == some EEXIST) = true <;>
    simp_all [prop_an_input_is_not_made_by_the_actions_doing_if_something_is_there, gave_number, why_not_made, is_same_doing,
      THE_ACTIONS, THE_WORKERS, Statuses.notMade, CStyle.CCond.isTrue]

#property prop_a_failure_by_the_actions_doing_is_told_for_good by decide

#property prop_a_failure_by_the_workers_doing_makes_bazel_ask_again by decide

#property prop_an_action_that_leaves_too_large_an_output_is_told_so_for_good by decide

#property prop_an_action_without_room_for_its_output_makes_bazel_ask_again by decide

#property prop_an_action_whose_command_writes_too_much_is_told_so_for_good by decide

#property prop_an_action_whose_output_does_not_end_is_told_so_for_good by decide

#property prop_a_run_that_is_given_up_has_no_result_and_is_not_cached by
  intro status why
  simp [prop_a_run_that_is_given_up_has_no_result_and_is_not_cached, answer_when_given_up, Lost.status_of, has_no_result,
    Lost.names_no_missing_blob, Lost.is_to_be_cached, Execution.Performed.gaveUp, CStyle.CCond.isTrue]
  rfl
