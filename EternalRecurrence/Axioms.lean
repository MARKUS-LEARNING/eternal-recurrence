/-
Copyright (c) 2026 MARKUS-LEARNING. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MARKUS-LEARNING
-/
import EternalRecurrence.Argument
import EternalRecurrence.Audit
import EternalRecurrence.Tier0
import EternalRecurrence.Tier1
import EternalRecurrence.Tier2
import EternalRecurrence.Tier3
import EternalRecurrence.Tier4
import EternalRecurrence.Tier5
import EternalRecurrence.Tier6
import EternalRecurrence.ContinuousTime
import EternalRecurrence.Equilibrium
import EternalRecurrence.Oscillator

/-!
# What every proof rests on

`#print axioms` lists every axiom a theorem depends on. Lean's three standard ones are
`propext`, `Classical.choice` and `Quot.sound`. An unfinished proof would show up as `sorryAx`.

`#guard_msgs` turns each listing into a test: if any list ever changes, the build fails.
-/

namespace EternalRecurrence

/-! ## Every declaration

The listings below cover the headline theorems. `#audit_axioms` (see `Audit.lean`) covers every
declaration in every `EternalRecurrence` module, through its whole dependency closure: each may
use only Lean's three standard axioms. -/

#audit_axioms

/-! ## Tier0 -/

/-- info: 'eternal_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms _root_.eternal_recurrence

/-- info: 'counting_never_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms counting_never_returns

/-- info: 'simmel_wheels_never_realign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms _root_.simmel_wheels_never_realign

/-! ## Tier1 -/

/-- info: 'EternalRecurrence.eternal_recurrence_fintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eternal_recurrence_fintype

/-- info: 'EternalRecurrence.this_very_moment_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms this_very_moment_returns

/-- info: 'EternalRecurrence.every_state_returns_iff_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms every_state_returns_iff_bijective

/-- info: 'EternalRecurrence.transient_never_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms transient_never_returns

/-! ## Argument -/

/-- info: 'EternalRecurrence.Argument.nietzsche_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.nietzsche_argument

/-- info: 'EternalRecurrence.Argument.countless_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.countless_times

/-- info: 'EternalRecurrence.Argument.needs_fixed_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.needs_fixed_force

/-- info: 'EternalRecurrence.Argument.needs_finite_arrangements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.needs_finite_arrangements

/-- info: 'EternalRecurrence.Argument.needs_infinite_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.needs_infinite_past

/-- info: 'EternalRecurrence.Argument.needs_infinite_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.needs_infinite_future

/-- info: 'EternalRecurrence.Argument.needs_autonomous_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.needs_autonomous_law

/-- info: 'EternalRecurrence.Argument.every_history_has_time_dependent_law' does not depend on any axioms -/
#guard_msgs in
#print axioms Argument.every_history_has_time_dependent_law

/-- info: 'EternalRecurrence.Argument.two_states_never_at_rest_period_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Argument.two_states_never_at_rest_period_two

/-- info: 'EternalRecurrence.Argument.needs_autonomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.needs_autonomy

/-- info: 'EternalRecurrence.Argument.autonomy_by_clock_has_infinitely_many_states' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Argument.autonomy_by_clock_has_infinitely_many_states

/-- info: 'EternalRecurrence.Argument.great_year_of_periodic_time_dependence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Argument.great_year_of_periodic_time_dependence

/-- info: 'EternalRecurrence.Argument.actual_subset_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.actual_subset_admissible

/-- info: 'EternalRecurrence.Argument.needs_still_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.needs_still_moving

/-- info: 'EternalRecurrence.Argument.possible_states_need_not_occur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.possible_states_need_not_occur

/-- info: 'EternalRecurrence.Argument.every_possible_state_recurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.every_possible_state_recurs

/-- info: 'EternalRecurrence.Argument.every_possible_state_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.every_possible_state_occurs

/-- info: 'EternalRecurrence.Argument.rest_without_fixed_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.rest_without_fixed_force

/-- info: 'EternalRecurrence.Argument.rest_without_finite_arrangements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.rest_without_finite_arrangements

/-- info: 'EternalRecurrence.Argument.returns_without_still_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.returns_without_still_moving

/-- info: 'EternalRecurrence.Argument.great_year_without_infinite_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Argument.great_year_without_infinite_future

/-- info: 'EternalRecurrence.Argument.never_at_rest_without_infinite_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Argument.never_at_rest_without_infinite_future

/-- info: 'EternalRecurrence.Argument.great_year_of_finite_states' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.great_year_of_finite_states

/-- info: 'EternalRecurrence.Argument.finite_states_of_great_year' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.finite_states_of_great_year

/-- info: 'EternalRecurrence.Argument.great_year_iff_finite_states' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.great_year_iff_finite_states

/-- info: 'EternalRecurrence.Argument.finite_states_need_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.finite_states_need_law

/-- info: 'EternalRecurrence.Argument.finite_states_need_infinite_past' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.finite_states_need_infinite_past

/-- info: 'EternalRecurrence.Argument.premises_consistent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.premises_consistent

/-- info: 'EternalRecurrence.Argument.great_year_iff_finite_states_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Argument.great_year_iff_finite_states_nonvacuous

/-- info: 'EternalRecurrence.Argument.returns_backward_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Argument.returns_backward_forever

/-! ## Tier2 -/

/-- info: 'EternalRecurrence.sqrt_two_wheels_never_realign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_two_wheels_never_realign

/-- info: 'EternalRecurrence.irrational_sqrt_iff_no_square_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms irrational_sqrt_iff_no_square_ratio

/-- info: 'EternalRecurrence.irrational_wheel_never_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms irrational_wheel_never_returns

/-- info: 'EternalRecurrence.rational_wheel_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rational_wheel_returns

/-- info: 'EternalRecurrence.wheels_never_realign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wheels_never_realign

/-- info: 'EternalRecurrence.wheels_never_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wheels_never_repeat

/-- info: 'EternalRecurrence.three_wheels_never_realign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_wheels_never_realign

/-- info: 'EternalRecurrence.irrational_wheel_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms irrational_wheel_dense

/-! ## Tier3 -/

/-- info: 'EternalRecurrence.poincare_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poincare_recurrence

/-- info: 'EternalRecurrence.poincare_recurrence_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poincare_recurrence_nhds

/-- info: 'EternalRecurrence.wheels_return_approximately' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wheels_return_approximately

/-- info: 'EternalRecurrence.sqrt_two_wheels_return_approximately' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_two_wheels_return_approximately

/-- info: 'EternalRecurrence.three_wheels_return_approximately' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_wheels_return_approximately

/-! ## Tier4 -/

/-- info: 'EternalRecurrence.markov_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms markov_recurrence

/-- info: 'EternalRecurrence.markov_chain_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms markov_chain_exists

/-- info: 'EternalRecurrence.swap_chain_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms swap_chain_periodic

/-! ## Tier5 -/

/-- info: 'EternalRecurrence.quantum_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quantum_recurrence

/-! ## Tier6 -/

/-- info: 'EternalRecurrence.OneTheorem.great_year_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.great_year_of_relation

/-- info: 'EternalRecurrence.OneTheorem.great_year_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.great_year_le_card

/-- info: 'EternalRecurrence.OneTheorem.dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.dirichlet

/-- info: 'EternalRecurrence.OneTheorem.great_years_iff_totallyBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.great_years_iff_totallyBounded

/-- info: 'EternalRecurrence.OneTheorem.approximate_great_year' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.approximate_great_year

/-- info: 'EternalRecurrence.OneTheorem.lossless_of_infinite_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.lossless_of_infinite_past

/-- info: 'EternalRecurrence.OneTheorem.compact_world_without_recurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.compact_world_without_recurrence

/-- info: 'EternalRecurrence.OneTheorem.finite_iff_every_lawful_history_recurs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.finite_iff_every_lawful_history_recurs

/-- info: 'EternalRecurrence.OneTheorem.quantum_great_year' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneTheorem.quantum_great_year

/-- info: 'EternalRecurrence.ContinuousTime.finite_world_cannot_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.finite_world_cannot_flow

/-- info: 'EternalRecurrence.ContinuousTime.finite_admissible_world_cannot_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.finite_admissible_world_cannot_flow

/-- info: 'EternalRecurrence.ContinuousTime.finite_level_in_flowing_space' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.finite_level_in_flowing_space

/-- info: 'EternalRecurrence.ContinuousTime.finite_world_can_flow_without_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.finite_world_can_flow_without_separation

/-- info: 'EternalRecurrence.ContinuousTime.infinitely_many_states_can_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.infinitely_many_states_can_flow

/-- info: 'EternalRecurrence.ContinuousTime.no_zeno' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.no_zeno

/-- info: 'EternalRecurrence.ContinuousTime.clock_period_of_repeating_durations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.clock_period_of_repeating_durations

/-- info: 'EternalRecurrence.ContinuousTime.clock_recurrence_of_lawful_tempo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.clock_recurrence_of_lawful_tempo

/-- info: 'EternalRecurrence.ContinuousTime.clock_needs_repeating_durations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.clock_needs_repeating_durations

/-- info: 'EternalRecurrence.ContinuousTime.zeno_without_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.zeno_without_lower_bound

/-- info: 'EternalRecurrence.ContinuousTime.infinite_time_one_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ContinuousTime.infinite_time_one_transition

/-- info: 'EternalRecurrence.Equilibrium.standstill_is_permanent' does not depend on any axioms -/
#guard_msgs in
#print axioms Equilibrium.standstill_is_permanent

/-- info: 'EternalRecurrence.Equilibrium.macro_constant_is_permanent' does not depend on any axioms -/
#guard_msgs in
#print axioms Equilibrium.macro_constant_is_permanent

/-- info: 'EternalRecurrence.Equilibrium.macro_constant_of_standstill' does not depend on any axioms -/
#guard_msgs in
#print axioms Equilibrium.macro_constant_of_standstill

/-- info: 'EternalRecurrence.Equilibrium.never_at_rest_compatible_with_constant_macrostate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.never_at_rest_compatible_with_constant_macrostate

/-- info: 'EternalRecurrence.Equilibrium.state_condition_always_of_permanent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.state_condition_always_of_permanent

/-- info: 'EternalRecurrence.Equilibrium.great_year_of_first_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.great_year_of_first_five

/-- info: 'EternalRecurrence.Equilibrium.no_permanent_condition_from_present_absence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.no_permanent_condition_from_present_absence

/-- info: 'EternalRecurrence.Equilibrium.permanent_condition_without_finite_arrangements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.permanent_condition_without_finite_arrangements

/-- info: 'EternalRecurrence.Equilibrium.permanent_condition_without_fixed_force' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.permanent_condition_without_fixed_force

/-- info: 'EternalRecurrence.Equilibrium.permanent_condition_without_infinite_past' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.permanent_condition_without_infinite_past

/-- info: 'EternalRecurrence.Equilibrium.permanent_condition_without_infinite_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.permanent_condition_without_infinite_future

/-- info: 'EternalRecurrence.Equilibrium.permanent_condition_without_autonomous_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.permanent_condition_without_autonomous_law

/-- info: 'EternalRecurrence.Equilibrium.observable_great_year' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Equilibrium.observable_great_year

/-- info: 'EternalRecurrence.Equilibrium.observable_great_year_without_micro' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Equilibrium.observable_great_year_without_micro

/-- info: 'EternalRecurrence.Argument.recurrence_without_finite_arrangements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Argument.recurrence_without_finite_arrangements


/-! ## Oscillator -/

/-- info: 'EternalRecurrence.Oscillator.flow_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.flow_solves

/-- info: 'EternalRecurrence.Oscillator.energy_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.energy_flow

/-- info: 'EternalRecurrence.Oscillator.flow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.flow_add

/-- info: 'EternalRecurrence.Oscillator.flow_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.flow_periodic

/-- info: 'EternalRecurrence.Oscillator.flow_clock_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.flow_clock_periodic

/-- info: 'EternalRecurrence.Oscillator.energy_level_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.energy_level_infinite

/-- info: 'EternalRecurrence.Oscillator.orbit_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.orbit_infinite

/-- info: 'EternalRecurrence.Oscillator.sampled_great_year_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.sampled_great_year_of_rational

/-- info: 'EternalRecurrence.Oscillator.sampled_no_great_year_of_irrational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.sampled_no_great_year_of_irrational

/-- info: 'EternalRecurrence.Oscillator.oscillator_recurrence_without_finite_arrangements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Oscillator.oscillator_recurrence_without_finite_arrangements

end EternalRecurrence
