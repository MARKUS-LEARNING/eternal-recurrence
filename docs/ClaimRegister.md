# Claim register

One row per headline theorem: each hypothesis with its status, the conclusion with its status, and any physical correspondence claimed. The default is none, and only the comparisons claim any. The statuses are those of [`Premises.md`](Premises.md): *direct textual statement*, *textual inference*, *formal assumption*, *proved consequence*, *physical correspondence*, *open problem*. The passages behind each premise are in [`TextualFoundations.md`](TextualFoundations.md).

Every headline theorem's docstring carries the same information in the same five fields (*What it shows*, *What it does not show*, *Hypotheses*, *Textual status*, *Physical correspondence*), so the code can be reviewed without this page. The exception is Tier 0, which is kept byte-identical to the original file; its rows are here only.

## The premises

| | Premise | Lean | Status |
|---|---|---|---|
| P1 | a fixed quantity of force | `FixedForce` | Direct textual statement |
| P2 | finitely many arrangements | `FiniteArrangements` | Direct textual statement; his derivation of it from P1 is not valid |
| P3 | an infinite past | `InfinitePast` | Direct textual statement |
| P4 | an infinite future | `InfiniteFuture` | Textual inference |
| P5 | an autonomous law | `AutonomousLaw` | Formal assumption, with textual motivation; excluding laws that depend on time is an open problem |
| P6 | not yet at rest | `StillMoving` | Textual inference (equilibrium read as rest) |

## The notebook argument

| Theorem | Hypotheses and their status | Conclusion | Physical correspondence |
|---|---|---|---|
| [`eternal_recurrence`](../EternalRecurrence/Tier0.lean) | Finitely many states (`Fin n`) and one rule `f`: formal assumptions. | Proved consequence: from some moment on, history repeats with a period `p > 0`. | None claimed. |
| [`counting_never_returns`](../EternalRecurrence/Tier0.lean) | None; a countermodel. | Proved consequence: counting never repeats a moment. | None claimed. |
| [`simmel_wheels_never_realign`](../EternalRecurrence/Tier0.lean) | None. | Proved consequence: `k² = 2t²` has no solution with `t > 0`. | None claimed. |
| [`eternal_recurrence_fintype`](../EternalRecurrence/Tier1.lean) | Finitely many states and one rule `f`: formal assumptions. | Proved consequence: a tail of moments that never return, then a loop, both within the number of states. | None claimed. |
| [`this_very_moment_returns`](../EternalRecurrence/Tier1.lean) | Finitely many states and a reversible rule: formal assumptions. | Proved consequence: the first moment itself returns, with no tail. | None claimed. |
| [`every_state_returns_iff_bijective`](../EternalRecurrence/Tier1.lean) | Finitely many states and one rule: formal assumptions. | Proved consequence: every state returns if and only if the rule is reversible. | None claimed. |
| [`transient_never_returns`](../EternalRecurrence/Tier1.lean) | None; a countermodel. | Proved consequence: a finite world with an irreversible rule in which the first moment is lost for good. | None claimed. |
| [`nietzsche_argument`](../EternalRecurrence/Argument.lean) | P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P4 (infinite future), P5 (autonomous law), P6 (not yet at rest) | Proved consequence: a great year, returns forever, never at rest. | None claimed. |
| [`needs_fixed_force`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P1 (fixed force); no great year and no returns, while the world never rests. | None claimed. |
| [`needs_finite_arrangements`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P2 (finitely many arrangements); no great year and no returns, while the world never rests. | None claimed. |
| [`needs_infinite_past`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P3 (infinite past); no great year, no returns, and the world comes to rest. | None claimed. |
| [`needs_infinite_future`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P4 (infinite future); a great year and a world never at rest, but the returns stop. | None claimed. |
| [`needs_autonomous_law`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P5 (autonomous law); no great year, no returns, and the world comes to rest. | None claimed. |
| [`needs_still_moving`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P6 (not yet at rest); a great year and returns forever, but the world is at rest. | None claimed. |
| [`rest_without_fixed_force`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P1 (fixed force), and the world comes to rest. | None claimed. |
| [`rest_without_finite_arrangements`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: the other five premises hold without P2 (finitely many arrangements), and the world comes to rest. | None claimed. |
| [`returns_without_still_moving`](../EternalRecurrence/Argument.lean) | P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P4 (infinite future), P5 (autonomous law) | Proved consequence: a great year and returns forever. | None claimed. |
| [`great_year_without_infinite_future`](../EternalRecurrence/Argument.lean) | P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P5 (autonomous law) | Proved consequence: a great year. | None claimed. |
| [`never_at_rest_without_infinite_future`](../EternalRecurrence/Argument.lean) | P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P5 (autonomous law), P6 (not yet at rest) | Proved consequence: never at rest. | None claimed. |
| [`returns_backward_forever`](../EternalRecurrence/Argument.lean) | P3 (infinite past); a great year (proved consequence of the premises). | Proved consequence: every moment recurs arbitrarily far back. | None claimed. |
| [`great_year_iff_finite_states`](../EternalRecurrence/Argument.lean) | P3 (infinite past), P5 (autonomous law) | Proved consequence: a great year if and only if finitely many actual states. | None claimed. |
| [`finite_states_need_law`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: an infinite past, finitely many actual states, no autonomous law, no great year. | None claimed. |
| [`finite_states_need_infinite_past`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: an autonomous law, finitely many actual states, a beginning, no great year. | None claimed. |
| [`possible_states_need_not_occur`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: all six premises hold, and some possible state never occurs. | None claimed. |
| [`every_possible_state_recurs`](../EternalRecurrence/Argument.lean) | P1 (fixed force), P4 (infinite future); `LawConnectsAllStates`, a law leading from every arrangement to every other (formal assumption, not stated in 1881). | Proved consequence: every arrangement of the world's force recurs after any moment. | None claimed. |
| [`every_possible_state_occurs`](../EternalRecurrence/Argument.lean) | P4 (infinite future); `LawConnectsAllStates` (formal assumption). | Proved consequence: every possible state occurs. | None claimed. |
| [`recurrence_without_finite_arrangements`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: P1 and P3–P6 hold, P2 fails, and the whole conclusion holds. | None claimed. |
| [`needs_autonomy`](../EternalRecurrence/Argument.lean) | None; a countermodel. | Proved consequence: three states, P1, P3, P4, change at every step and a time-dependent law; no great year, no returns. | None claimed. |
| [`every_history_has_time_dependent_law`](../EternalRecurrence/Argument.lean) | None. | Proved consequence: every history has a law that depends on time. | None claimed. |
| [`autonomy_by_clock_has_infinitely_many_states`](../EternalRecurrence/Argument.lean) | None. | Proved consequence: with an unbounded clock in the state, the law is autonomous and the states are infinitely many. | None claimed. |
| [`great_year_of_periodic_time_dependence`](../EternalRecurrence/Argument.lean) | A law periodic in time, finitely many actual states, all of time: formal assumptions. | Proved consequence: a great year. | None claimed. |
| [`finite_world_cannot_flow`](../EternalRecurrence/ContinuousTime.lean) | Finitely many states (from P1 and P2); separate states, a `T1Space` (textual inference from 11[202]); a continuous history (the alternative tested). | Proved consequence: the history is constant. | None claimed. |
| [`infinitely_many_states_can_flow`](../EternalRecurrence/ContinuousTime.lean) | None; a countermodel. | Proved consequence: a wheel turns continuously and does not stand still. | None claimed. |
| [`no_zeno`](../EternalRecurrence/ContinuousTime.lean) | A positive lower bound on durations (formal assumption). | Proved consequence: the arrangements fill all of clock time. | None claimed. |
| [`zeno_without_lower_bound`](../EternalRecurrence/ContinuousTime.lean) | None; a countermodel. | Proved consequence: positive durations, an autonomous law, two states, and transitions converging in finite time. | None claimed. |
| [`infinite_time_one_transition`](../EternalRecurrence/ContinuousTime.lean) | None; a countermodel. | Proved consequence: infinite clock time with one transition, which no covering tick description fits. | None claimed. |
| [`clock_period_of_repeating_durations`](../EternalRecurrence/ContinuousTime.lean) | A great year on all of time (proved consequence of the premises); durations that repeat, positive durations, a piecewise-constant history covering clock time (formal assumptions). | Proved consequence: one stretch of clock time brings every instant back. | None claimed. |
| [`clock_recurrence_of_lawful_tempo`](../EternalRecurrence/ContinuousTime.lean) | P5 on all of time; finitely many actual states (from P1 and P2); a duration fixed by each arrangement (textual inference from "vollkommen gleiche" states); a piecewise-constant history (formal assumption). | Proved consequence: the arrangements cover clock time, and the clock recurs. | None claimed. |
| [`clock_needs_repeating_durations`](../EternalRecurrence/ContinuousTime.lean) | None; a countermodel. | Proved consequence: the arrangements have a great year, the clock does not recur. | None claimed. |
| [`never_at_rest_compatible_with_constant_macrostate`](../EternalRecurrence/Equilibrium.lean) | None; a countermodel. | Proved consequence: all six premises and the whole conclusion, with a non-trivial macrostate that never changes. | None claimed. |
| [`state_condition_always_of_permanent`](../EternalRecurrence/Equilibrium.lean) | A great year on all of time. | Proved consequence: a condition of the state holding from some moment holds always. | None claimed. |
| [`no_permanent_condition_from_present_absence`](../EternalRecurrence/Equilibrium.lean) | P1 (fixed force), P2 (finitely many arrangements), P3 (infinite past), P4 (infinite future), P5 (autonomous law); a moment at which the condition fails (textual inference from 11[245]). | Proved consequence: the condition is never established for good. | None claimed. |
| [`permanent_condition_without_…`](../EternalRecurrence/Equilibrium.lean) | None; five countermodels, one per premise. | Proved consequence: each premise of `no_permanent_condition_from_present_absence` is needed. | None claimed. |

## Comparisons: different questions from Nietzsche's

| Theorem | Hypotheses and their status | Conclusion | Physical correspondence |
|---|---|---|---|
| [`irrational_sqrt_iff_no_square_ratio`](../EternalRecurrence/Tier2.lean) | A natural number `n`. | Proved consequence: `√n` is irrational exactly when `k² = n t²` has no solution with `t > 0`. | None claimed. |
| [`irrational_wheel_never_returns`](../EternalRecurrence/Tier2.lean) | A wheel turning by an irrational step (formal assumption). | Proved consequence: it never repeats a position. | None claimed. |
| [`rational_wheel_returns`](../EternalRecurrence/Tier2.lean) | A wheel turning by `p/q` (formal assumption). | Proved consequence: it is back after `q` ticks. | None claimed. |
| [`wheels_never_realign`](../EternalRecurrence/Tier2.lean) | Two wheels at an irrational speed ratio (formal assumption). | Proved consequence: they never realign at any real time but `0`. | None claimed. |
| [`sqrt_two_wheels_never_realign`](../EternalRecurrence/Tier2.lean) | None. | Proved consequence: the 1 : √2 wheels never realign. | None claimed. |
| [`three_wheels_never_realign`](../EternalRecurrence/Tier2.lean) | None. | Proved consequence: Simmel's three wheels (speeds 1, 2, 1/π) never realign. | None claimed. |
| [`wheels_never_repeat`](../EternalRecurrence/Tier2.lean) | Two wheels at an irrational speed ratio (formal assumption). | Proved consequence: the pair never shows the same configuration twice. | None claimed. |
| [`irrational_wheel_dense`](../EternalRecurrence/Tier2.lean) | An irrational step (formal assumption). | Proved consequence: the orbit comes arbitrarily close to every position. | None claimed. |
| [`poincare_recurrence`](../EternalRecurrence/Tier3.lean) | A measure-preserving map on a space of finite total measure (formal assumption, not Nietzsche's). | Proved consequence (wrapped from Mathlib): almost every point of a region returns to it infinitely often. | Established physics, not formalized here: a Hamiltonian flow preserves phase-space volume (Liouville's theorem), so on a bounded energy surface this theorem applies to it. Mathlib has no Hamiltonian flows. |
| [`poincare_recurrence_nhds`](../EternalRecurrence/Tier3.lean) | As `poincare_recurrence`, with a second-countable topology (formal assumption). | Proved consequence (wrapped from Mathlib): almost every point comes back arbitrarily close to itself. | Established physics, not formalized here: a Hamiltonian flow preserves phase-space volume (Liouville's theorem), so on a bounded energy surface this theorem applies to it. Mathlib has no Hamiltonian flows. |
| [`wheels_return_approximately`](../EternalRecurrence/Tier3.lean) | Finitely many wheels at any speeds. | Proved consequence: they nearly realign infinitely often. | None claimed. |
| [`sqrt_two_wheels_return_approximately`](../EternalRecurrence/Tier3.lean) | None. | Proved consequence: the 1 : √2 pair nearly realigns infinitely often, and never exactly. | None claimed. |
| [`three_wheels_return_approximately`](../EternalRecurrence/Tier3.lean) | None. | Proved consequence: Simmel's three wheels nearly realign infinitely often, and never exactly. | None claimed. |
| [`markov_recurrence`](../EternalRecurrence/Tier4.lean) | A finite world run by chance: a Markov chain with an irreducible table of odds (formal assumption, not Nietzsche's). | Proved consequence: almost surely, every state is visited infinitely often. | None claimed. |
| [`markov_chain_exists`](../EternalRecurrence/Tier4.lean) | A table of odds and a starting state. | Proved consequence: a Markov chain with those odds exists. | None claimed. |
| [`swap_chain_periodic`](../EternalRecurrence/Tier4.lean) | The swap table (formal assumption). | Proved consequence: almost surely the chain has period 2. | None claimed. |
| [`quantum_recurrence`](../EternalRecurrence/Tier5.lean) | A finite-dimensional Hilbert space and a self-adjoint Hamiltonian (formal assumptions, not Nietzsche's). | Proved consequence: the state comes back arbitrarily close, infinitely often. | Established physics: a closed quantum system whose state space is finite-dimensional evolves by `exp(-iHt)`; this is that evolution. |
| [`flow_solves`](../EternalRecurrence/Oscillator.lean) | A nonzero frequency. | Proved consequence: the explicit motion solves `x' = p`, `p' = -ω² x`. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). |
| [`energy_flow`](../EternalRecurrence/Oscillator.lean) | A nonzero frequency. | Proved consequence: the energy `(p² + ω² x²)/2` is conserved. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). |
| [`flow_add`](../EternalRecurrence/Oscillator.lean) | A nonzero frequency. | Proved consequence: the law does not depend on the time. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). |
| [`flow_periodic`](../EternalRecurrence/Oscillator.lean) | A nonzero frequency. | Proved consequence: exact return after `2π/ω`. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). |
| [`energy_level_infinite`](../EternalRecurrence/Oscillator.lean) | A positive frequency and a positive energy. | Proved consequence: infinitely many states of that energy. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). |
| [`orbit_infinite`](../EternalRecurrence/Oscillator.lean) | A positive frequency; a state other than the origin. | Proved consequence: the motion passes through infinitely many states. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). |
| [`sampled_great_year_of_rational`](../EternalRecurrence/Oscillator.lean) | A positive frequency; a tick that is a rational fraction of the period (formal assumption). | Proved consequence: a great year, with finitely many actual states. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). Observed at ticks. |
| [`sampled_no_great_year_of_irrational`](../EternalRecurrence/Oscillator.lean) | A positive frequency; a state other than the origin; an irrational ratio of tick to period (formal assumption). | Proved consequence: no great year, and infinitely many actual states. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). Observed at ticks. |
| [`oscillator_recurrence_without_finite_arrangements`](../EternalRecurrence/Oscillator.lean) | None; a countermodel. | Proved consequence: P1 and P3–P6 hold with energy as the force, P2 fails, and the whole conclusion holds. | Established physics: a unit mass on a linear spring (Hooke's law with Newton's second law). Observed every half period. |
