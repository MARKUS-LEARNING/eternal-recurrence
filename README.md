# Eternal Recurrence, checked in Lean

[![Lean](https://github.com/MARKUS-LEARNING/eternal-recurrence/actions/workflows/lean.yml/badge.svg)](https://github.com/MARKUS-LEARNING/eternal-recurrence/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25139608.svg)](https://doi.org/10.5281/zenodo.25139608)

**[Guided abstract](https://markus-learning.github.io/eternal-recurrence/)**: an interactive tour of the argument, what each premise does, and how each claim is checked.

In 1881 Friedrich Nietzsche wrote down an argument that everything that happens will happen again, forever. This project writes that argument, the main objection to it, and its true modern descendants in Lean 4, a language in which a computer checks every step of a proof.

**Scope.** This is a reconstruction of the argument in Nietzsche's notebooks of 1881–1888, read alongside his published works and in the spirit of his philosophy. It is not a claim about his doctrine, or about whether he held the recurrence to be true. Each premise is stated as strongly as his own words and no more, and its Lean docstring quotes them. Where one of his inferences fails, the project says so rather than changing his premises.

**What was proved.** Nietzsche's argument is valid: from six explicit premises it follows that every moment returns, infinitely often, and that the world never comes to rest. Each premise is needed: dropping any one of them allows a world where some part of that conclusion fails. The infinite future does the least work: it is needed only for the "infinitely often". The great year and the restlessness follow from the infinite past. His stronger claim, that every *possible* state of the world must occur, does not follow. A further premise rescues it, but one so strong that it does most of the work itself. Georg Simmel's objection is also right: two wheels turning at speeds 1 and √2 never line up again. Henri Poincaré's theorem reconciles the two: the wheels never return *exactly*, but they return *as closely as you like*, infinitely often. The same holds, with probability 1, for finite worlds run by fixed odds in which every state can reach every other, and for quantum systems whose space of states is finite-dimensional.

## Exact return or only approximate

Nietzsche needs exact return: "vollkommen gleicher Zustände", perfectly identical states (11[245]). Whether a world gives it turns on one thing, whether it takes finitely many states.

| | Finitely many states | A continuum of states |
|---|---|---|
| **Exact return** | Yes. Given an infinite past and a fixed law, the great year holds exactly when the states are finitely many (`great_year_iff_finite_states`). | Not in general. Two wheels at an irrational speed ratio never show the same configuration twice (`wheels_never_repeat`), and neither does Simmel's machine of 1907 (`three_wheels_never_realign`). |
| **Approximate return** | Follows from exact return. | Yes. The same wheels come back as close as you like, infinitely often (`wheels_return_approximately`), as do almost all states of a finite-volume system (`poincare_recurrence_nhds`) and every state of a finite-dimensional quantum system (`quantum_recurrence`). |

So the left column proves Nietzsche's claim and the right column shows what replaces it without finiteness. Simmel's objection is the step from left to right, and Poincaré's theorem is what survives it. The note on [kinds of recurrence](docs/KindsOfRecurrence.md) gives every sense of return proved here and which imply which.

## Results

### The notebook argument

Nietzsche's own argument, from the notebooks of 1881: the abstract core (Tiers 0 and 1), the six premises and what each does ([`Argument.lean`](EternalRecurrence/Argument.lean)), clock time ([`ContinuousTime.lean`](EternalRecurrence/ContinuousTime.lean)) and equilibrium ([`Equilibrium.lean`](EternalRecurrence/Equilibrium.lean)). [`docs/ClaimRegister.md`](docs/ClaimRegister.md) gives the status of every hypothesis of every theorem here, and [`docs/TextualFoundations.md`](docs/TextualFoundations.md) the passages behind each premise.

| Part | Theorem | In words | Mathematics | Lean proof |
|---|---|---|---|---|
| [0](EternalRecurrence/Tier0.lean) | `eternal_recurrence` | A world with `n` states and a fixed rule ends up in a loop. | Classical | Proved from scratch |
| 0 | `counting_never_returns` | Counting 0, 1, 2, … never repeats. | Classical | Proved from scratch |
| 0 | `simmel_wheels_never_realign` | `k² = 2t²` has no solution with `t > 0`. | Classical (irrationality of √2) | Proved from scratch |
| [1](EternalRecurrence/Tier1.lean) | `eternal_recurrence_fintype` | History is a tail whose moments never return, then a loop. Late moments match exactly when they differ by a multiple of the loop length. Tail and loop fit within the number of states. | Classical | Proved |
| 1 | `this_very_moment_returns` | If the rule is reversible there is no tail: the first moment itself returns. | Classical | Proved |
| 1 | `every_state_returns_iff_bijective` | In a finite world, every state returns if and only if the rule is reversible. | Classical | Proved |
| 1 | `transient_never_returns` | Without reversibility a moment can be lost for good. | Classical | Proved |
| [Argument](EternalRecurrence/Argument.lean) | `nietzsche_argument` | The six premises imply a great year that brings back every moment, returns without end, and a world that never rests. | This project's model | Proved |
| Argument | `needs_…` (six theorems) | Drop any one premise: a world where the other five hold and the conclusion fails. | This project's model | Proved |
| Argument | `needs_autonomy` | Finitely many states, a fixed force, all of time, change at every step and a law that depends on the moment: no recurrence. The argument needs an *autonomous* law, not determinism in general. | This project's model | Proved |
| Argument | `rest_without_fixed_force`, `rest_without_finite_arrangements` | Without either of the first two premises, the world may come to rest. | This project's model | Proved |
| Argument | `returns_without_still_moving` | Without "not yet at rest", the great year and the returns still follow. | This project's model | Proved |
| Argument | `great_year_without_infinite_future` | Without an infinite future the great year still follows, from four premises. | This project's model | Proved |
| Argument | `never_at_rest_without_infinite_future` | Without an infinite future the world still never rests. | This project's model | Proved |
| Argument | `returns_backward_forever` | With an infinite past, a great year also runs backwards: every moment repeats as far back as you like. | This project's model | Proved |
| Argument | `great_year_iff_finite_states` | With an infinite past and a fixed law, the great year holds exactly when the world takes only finitely many states. | This project's model | Proved |
| Argument | `finite_states_need_law`, `finite_states_need_infinite_past` | Without the law, or without the infinite past, finitely many states need not give a great year. | This project's model | Proved |
| Argument | `possible_states_need_not_occur` | The six premises do not imply that every possible state occurs. | This project's model | Proved |
| Argument | `every_possible_state_recurs` | A law connecting all possible states makes every one of them recur forever, given only a fixed force and an infinite future besides. | This project's model | Proved |
| Argument | `every_possible_state_occurs` | The same law, with an infinite future alone, makes every possible state occur. | This project's model | Proved |
| [Continuous time](EternalRecurrence/ContinuousTime.lean) | `finite_admissible_world_cannot_flow` | A history that keeps a force with finitely many admissible arrangements cannot change continuously, if distinct arrangements are separated, which is an assumption (`finite_world_can_flow_without_separation`). With infinitely many states the world can flow (`infinitely_many_states_can_flow`), and premise 2 does not make the whole state space finite (`finite_level_in_flowing_space`). | Classical (connectedness) | Proved |
| Continuous time | `no_zeno` | If no arrangement lasts less than some fixed time, infinitely many arrangements take infinitely long. The lower bound is assumed. | Classical | Proved |
| Continuous time | `zeno_without_lower_bound` | Positive durations that depend on the occurrence, not the arrangement: infinitely many transitions crowd into a finite stretch of time, even with finitely many states and an autonomous law. | Classical (Zeno) | Proved |
| Continuous time | `infinite_time_one_transition` | Infinite clock time with a single transition: infinite time does not give infinitely many completed transitions. | This project's model | Proved |
| Continuous time | `clock_recurrence_of_lawful_tempo` | Finitely many states, a law, and a tempo fixed by each arrangement: the world recurs exactly in clock time. Without repeating durations it need not (`clock_needs_repeating_durations`). | This project's model | Proved |
| [Equilibrium](EternalRecurrence/Equilibrium.lean) | `no_permanent_condition_from_present_absence` | Under the first five premises, a condition of the complete arrangement that fails now is never established for good. `NeverAtRest` alone cannot tell a constant macrostate from a standstill (`never_at_rest_compatible_with_constant_macrostate`), and each premise is needed (`permanent_condition_without_…`). Not a claim that heat death is physically impossible. | This project's model | Proved |

### Comparisons: different questions from Nietzsche's

Each tier below asks a different question from Nietzsche's: what happens without finitely many states, or with chance in place of necessity. None formalizes a passage of his.

- **Tier 2** answers Georg Simmel's objection (1907): with a continuum of states, wheels at an irrational speed ratio never realign.
- **Tier 3** is what survives that objection: Poincaré's approximate recurrence.
- **Tier 4** replaces necessity by chance.
- **Tier 5** is quantum recurrence. A finite-dimensional Hilbert space has finitely many energy levels but still infinitely many possible states, a continuum of them, so the return is approximate, not Nietzsche's exact return.
- **Tier 6** asks what the tiers share. Replace "the same state" by any relation the law preserves, and one pigeonhole argument gives Nietzsche's great year, Dirichlet's approximation theorem and quantum recurrence, with a bound on the period. Poincaré recurrence and Markov chains are not cases of it.
- **The oscillator** is the physical counterpart of `recurrence_without_finite_arrangements`. A mass on a spring conserves its energy, obeys an autonomous law and has infinitely many states of each energy, yet returns exactly. So finitely many arrangements are one route to Nietzsche's conclusion, not a necessity of it. Observed at ticks, it has a great year exactly when the tick is a rational fraction of the period: `great_year_iff_finite_states` in a physical system.

| Tier | Theorem | In words | Mathematics | Lean proof |
|---|---|---|---|---|
| [2](EternalRecurrence/Tier2.lean) | `irrational_sqrt_iff_no_square_ratio` | `√n` is irrational exactly when `k² = nt²` has no solution with `t > 0`. | Classical | Proved |
| 2 | `irrational_wheel_never_returns` | A wheel turning by an irrational step never repeats a position. | Classical | Proved |
| 2 | `rational_wheel_returns` | A wheel turning by `p/q` is back after `q` ticks. | Classical | Proved |
| 2 | `wheels_never_realign`, `sqrt_two_wheels_never_realign`, `three_wheels_never_realign` | Wheels at an irrational speed ratio never realign, at any real time; this covers the 1 : √2 pair and Simmel's own three wheels (speeds 1, 2, 1/π, from his 1907 book). | Classical; three wheels from Simmel (1907) | Proved |
| 2 | `wheels_never_repeat` | Two wheels at an irrational speed ratio never show the same configuration twice. | Classical | Proved |
| 2 | `irrational_wheel_dense` | The irrational wheel comes arbitrarily close to every position. | Classical (Kronecker) | Short proof from Mathlib results |
| [3](EternalRecurrence/Tier3.lean) | `poincare_recurrence` | If the rule preserves a finite total size, almost every state returns to its region infinitely often. | Classical (Poincaré, 1890) | Wrapped from Mathlib |
| 3 | `poincare_recurrence_nhds` | If the states also form a space with a countable basis of regions, almost every state comes back arbitrarily close to itself. | Classical (Poincaré, 1890) | Wrapped from Mathlib |
| 3 | `wheels_return_approximately` | Any finite set of wheels, at any speeds, nearly realigns infinitely often. | Classical (Dirichlet, Kronecker) | Proved |
| 3 | `sqrt_two_wheels_return_approximately`, `three_wheels_return_approximately` | The 1 : √2 pair, and Simmel's three wheels, nearly realign infinitely often, and never exactly. | Classical | Proved |
| [4](EternalRecurrence/Tier4.lean) | `markov_recurrence` | In a finite world run by chance, where every state can reach every other, each state is visited infinitely often with probability 1. | Classical | Proved |
| 4 | `markov_chain_exists` | Such random worlds exist for every table of odds. | Classical (Ionescu-Tulcea, 1949) | Proved, using Mathlib's Ionescu-Tulcea theorem |
| 4 | `swap_chain_periodic` | Chance does not rule out a loop: an irreducible chain can be exactly periodic. | Classical | Proved |
| [5](EternalRecurrence/Tier5.lean) | `quantum_recurrence` | A quantum system with a finite-dimensional space of states (so finitely many energy levels) nearly returns to its starting state infinitely often. | Classical (Bocchieri and Loinger, 1957) | Proved |
| 5 | Infinitely many energy levels | Bocchieri and Loinger's full 1957 theorem. | Classical (Bocchieri and Loinger, 1957) | Not formalized; see the [note](docs/QuantumRecurrence.md) |
| [6](EternalRecurrence/Tier6.lean) | `great_year_of_relation` | If time has no beginning, the law preserves a relation, and `N` boxes sort the states into related ones, one period of at most `N` relates every moment to the one that much later. | Known ingredients; no exact match found in a short literature search | Proved |
| 6 | `great_year_le_card`, `approximate_great_year`, `quantum_great_year` | Three cases: a great year no longer than the number of actual states; an approximate one no longer than the number of boxes; and one period that serves every moment of a finite-dimensional quantum history. | Classical ingredients | Proved |
| 6 | `dirichlet` | One multiplier `p ≤ Mⁿ` brings `n` real numbers within `1/M` of whole numbers. | Classical (Dirichlet, 1842) | Proved, as a case of `great_year_of_relation` |
| 6 | `great_years_iff_totallyBounded` | Under a law that never pulls states apart: finitely many boxes suffice at every scale if and only if approximate great years occur with bounded gaps at every scale. | Essentially Bochner's criterion for almost periodic functions | Proved |
| 6 | `lossless_of_infinite_past` | Under such a law, a totally bounded history without beginning or end loses nothing: every distance is kept. | Close to known results on non-expansive maps | Proved |
| 6 | `compact_world_without_recurrence` | `x ↦ x²` on `[0, 1]`: compact, lawful and without beginning, yet it never comes close to repeating. | Classical | Proved |
| 6 | `finite_iff_every_lawful_history_recurs` | A set is finite exactly when every lawful history in it, without beginning or end, has a great year. | Elementary | Proved |
| [Oscillator](EternalRecurrence/Oscillator.lean) | `flow_solves`, `energy_flow`, `flow_periodic` | A mass on a spring: the explicit motion solves Newton's equation, conserves energy, and returns exactly after `2π/ω`. | Classical | Proved |
| Oscillator | `energy_level_infinite`, `orbit_infinite` | Each positive energy has infinitely many states, and the motion passes continuously through infinitely many of them. | Classical | Proved |
| Oscillator | `sampled_great_year_of_rational`, `sampled_no_great_year_of_irrational` | Observed every `τ` seconds: a great year if `ωτ/2π` is rational, none if it is irrational. | Classical | Proved |
| Oscillator | `oscillator_recurrence_without_finite_arrangements` | Observed at half-turns: every premise but finitely many arrangements, and the whole conclusion. | This project's model | Proved |

**What is new here.** The *Mathematics* column says where each result comes from. Everything marked *Classical* is known mathematics: what this project adds there is a Lean proof and an explanation, and for the rows wrapped from Mathlib little more than a restatement. The rows marked *This project's model* are about the formal model of Nietzsche's argument built here. They are simple, and they are only as good as the match between that model and his text. The note on [kinds of recurrence](docs/KindsOfRecurrence.md) sets out which of these results imply which.

**Related work.** Formalizing a classic philosophical argument and asking which premises it really needs has precedents. Paul Oppenheimer and Edward Zalta ran Anselm's ontological argument through an automated theorem prover, which found a proof needing only one of its three non-logical premises. Christoph Benzmüller and Bruno Woltzenlogel Paleo checked Gödel's ontological proof with higher-order provers and found an inconsistency in one version of it. This project applies the method to the eternal recurrence. Its premise table settles all 64 combinations of the six premises, and the [premises note](docs/Premises.md) sets each premise beside Nietzsche's words and the rival readings of the recurrence.

"Proved" means proved in this repository, with Mathlib's general lemmas as tools. "Wrapped" means Mathlib already had the theorem, and it is restated here in plain terms.

## What Lean settled about Nietzsche

**The logic is valid.** [`Argument.lean`](EternalRecurrence/Argument.lean) lists the premises: a fixed quantity of force, finitely many arrangements of that force, an infinite past, an infinite future, an autonomous law (one rule taking each state to the next, the same at every moment), and a world not yet at rest. The conclusion follows from these, and each premise is needed for some part of it. It has three parts: a *great year* (one period brings every moment back; if time stops, the last moments repeat earlier ones), *returns forever* (each moment comes back after any time you name), and *never at rest*.

**Each premise does a specific job.** Drop one premise and ask which parts of the conclusion still follow from the other five. A world where a part fails shows it does not follow (✗). Showing that a part does follow (✓) takes a proof about every world. Every ✓ and ✗ below is a theorem:

| Premise dropped | Great year | Returns forever | Never at rest |
|---|:-:|:-:|:-:|
| fixed force | ✗ | ✗ | ✗ |
| finitely many arrangements | ✗ | ✗ | ✗ |
| infinite past | ✗ | ✗ | ✗ |
| infinite future | ✓ | ✗ | ✓ |
| autonomous law | ✗ | ✗ | ✗ |
| not yet at rest | ✓ | ✓ | ✗ |

Every ✗ world satisfies all five other premises, so each conclusion has exactly one smallest set of premises that gives it, and every larger set gives it too. This settles all 64 combinations of the six premises:

| Conclusion | Smallest set of premises | Proved by |
|---|---|---|
| Great year | fixed force, finitely many arrangements, infinite past, autonomous law | `great_year_without_infinite_future` |
| Returns forever | the same four, plus the infinite future | `returns_without_still_moving` |
| Never at rest | the same four, plus "not yet at rest" | `never_at_rest_without_infinite_future` |

**The infinite future does the least work.** The two infinite-future cells stayed open until version 0.3.0. Even if time stops at a last moment, an infinite past is enough for the great year and the restlessness. Some state must have occurred ever further back in time, since there are infinitely many past moments and finitely many arrangements; so every moment lies on one loop of the law. And if the world ever stood still, the law would hold it still, so it would never have moved at all. Only "returns forever" needs the future. This is the argument of Nietzsche's notebooks. In 11[245] (1881) an equilibrium, once reached, would still last; and since "counted backwards from every moment an infinity has already elapsed", the present state has already been here "a second, a third time". In 36[15] (1885, *The Will to Power* §1062), had the world been able to stand still "for only one moment", all becoming would long since have ended. The argument for these two cells was worked out by MARKUS-LEARNING and formalized with Claude.

The asymmetry has a source: the law runs forward, each state fixing the next one. With a law running backward, the infinite past and the infinite future would trade roles.

**Becoming in steps.** On one reading, Nietzsche's picture of becoming is one of steps: in 11[245] "es bewegt sich alles Werden in der Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände" (all becoming moves in the repetition of a determinate number of perfectly identical states). The passage counts states and does not say how the world passes from one to the next, so this is a *textual inference*. [`ContinuousTime.lean`](EternalRecurrence/ContinuousTime.lean) puts clock time back and separates what is proved from what is assumed. A history that keeps a force with finitely many admissible arrangements cannot change continuously, since it would need arrangements in between (`finite_admissible_world_cannot_flow`). That needs distinct arrangements to be separated in a topology on the states, a *formal assumption*: without it, even finitely many states can flow (`finite_world_can_flow_without_separation`). 11[202]'s two different total arrangements that "can have nothing the same" motivate it, but speak of what arrangements share, not of nearness. Premise 2 makes one level of the force finite, not the whole state space (`finite_level_in_flowing_space`). That does not force ticks. The tick model adds three assumptions of its own: change happens by jumps; each arrangement lasts a finite, positive time; and those times have a positive lower bound. Nietzsche reasons from infinite time to infinitely many states (11[202]). That needs every arrangement to end, which the model assumes, reading his "never at rest" in clock time (36[15]); without it, infinite time can hold a single transition (`infinite_time_one_transition`). The other direction needs the lower bound (`no_zeno`). It follows if each arrangement fixes its own duration, since among finitely many there is a shortest; if the duration depends on the occurrence instead, infinitely many transitions can crowd into a finite stretch of time (`zeno_without_lower_bound`). The world recurs exactly in clock time if the durations repeat with the arrangements (`clock_period_of_repeating_durations`). That holds if each arrangement fixes its own duration, a premise Nietzsche does not state (`clock_recurrence_of_lawful_tempo`). If the tempo can change, the arrangements still recur but the clock need not (`clock_needs_repeating_durations`). So the return that holds unconditionally is a return of kind, the same arrangement after the same number of steps, not of the same clock instant. Nietzsche's name for the doctrine says as much: "Die Wiederkunft des Gleichen" (11[141]), the return of the same. "Time is discrete in its arrangements and continuous as becoming" and the return of kind are MARKUS-LEARNING's formulations, worked out with the answers behind these results and formalized with Claude; that duration may be relative is the project's reading, not Nietzsche's.

**Given an infinite past and an autonomous law, the great year is exactly a finite world.** Given an infinite past and an autonomous law, one period brings every moment back if and only if the world only ever takes finitely many states (`great_year_iff_finite_states`). One direction is the argument above. For the other, take any `p` consecutive moments, where `p` is the period: a moment before them walks forward into them a period at a time, a moment after them walks back, and the state never changes on the way. So the world shows at most `p` states. This is Nietzsche's own formulation: in 11[245] all becoming moves "in the repetition of a determinate number of perfectly identical states". It also locates the dispute. Fixed force and finite arrangements do one job, to make the world's states finitely many (`finite_states_of_force`). Any world with an infinite past and a law but no great year must take infinitely many states, and that is exactly what Simmel's wheels do. Both hypotheses are needed (`finite_states_need_law`, `finite_states_need_infinite_past`). The window argument was worked out by MARKUS-LEARNING and formalized with Claude.

**One step is a hidden premise.** Nietzsche infers "finitely many states" from "a fixed quantity of force". That does not follow. The premise used here is only as strong as his own wording in 11[202], where the combinations "of this force" are "determinate and not infinite": it constrains the amounts of force the world actually has, and says nothing about other amounts. `needs_finite_arrangements` gives a world whose force never changes, with infinitely many states, where nothing returns. This is where Simmel's objection lands. The premise is needed for *his deduction*, not for recurrence itself: a world can recur exactly with infinitely many possible arrangements at its one amount of force, as a harmonic oscillator does (`recurrence_without_finite_arrangements`). What recurrence needs, given a law and an infinite past, is finitely many *actual* states (`great_year_iff_finite_states`).

Three kinds of state are kept apart:

| Kind of state | Finite? | What it does |
|---|---|---|
| Possible: all of `S` | not assumed | nothing |
| Admissible: those holding the world's amount of force (`Admissible`) | assumed, premise 2 (*formal assumption*) | sufficient for the conclusion with the other five premises (`nietzsche_argument`); not necessary (`recurrence_without_finite_arrangements`) |
| Actual: those the world takes (`Actual`) | derived | necessary and sufficient for a great year, under the hypotheses of `great_year_iff_finite_states`: an autonomous law and an infinite past |

Two non-implications go together. Conservation does not imply finitely many admissible states (`needs_finite_arrangements`). And infinitely many admissible states do not imply that nothing returns (`recurrence_without_finite_arrangements`). So Nietzsche's finite-arrangement premise is one route to recurrence, not a mathematical necessity of it.

**The premises answer the physics of his day.** The fixed quantity of force is the first law of thermodynamics: energy is neither created nor destroyed. Rudolf Clausius (1865) put the two laws together as "the energy of the world is constant; the entropy of the world tends to a maximum". The second sentence predicts a final equilibrium, the heat death of the universe. Nietzsche answers it by name in 14[188]: if mechanism cannot escape the final state that "Thompson" (William Thomson, Lord Kelvin) drew from it, mechanism is refuted; and if the world could reach an equilibrium, "this state would have to have been reached. But it has not been reached." Conservation alone does not give finitely many states, though: a fixed amount of energy can be spread over a continuum of arrangements. That gap is the hidden premise above.

**Standstill, a constant macrostate, and a permanent condition.** "Equilibrium" can mean several things, and the project keeps them apart ([`Equilibrium.lean`](EternalRecurrence/Equilibrium.lean)): a *mechanical standstill*, where the complete arrangement stops changing; a *constant macrostate*, where a coarse description of the whole stops changing while the parts keep moving; and, covering both, a *permanent condition* of the arrangement. Which of these, if any, is the final state Nietzsche argues against is contested, and is not settled by definition. In 1881 he ties equilibrium to rest and standstill (11[148], 11[190]), yet also denies that the "dead" is the motionless: "Als ob es etwas Bewegungsloses gäbe!" (as if there were anything motionless, 11[150]). In 1888 he widens the target to any state with "die Dauer, die Unveränderlichkeit, das Ein-für-alle-Mal" (duration, unchangeability, the once-for-all, 14[188]), in the note that names Thompson. What is proved holds on every reading. `NeverAtRest` by itself cannot tell a constant macrostate from a standstill: all six premises and the conclusion hold in a four-state world whose arrangement changes at every step while a non-trivial coarse description never changes (`never_at_rest_compatible_with_constant_macrostate`). But under the first five premises, any condition of the complete arrangement that fails now is never established for good (`no_permanent_condition_from_present_absence`). The chain runs through the great year: with exact return, every earlier moment comes round again after the condition took hold (`state_condition_always_of_permanent`). The present-state premise is his own: "Der augenblickliche Zustand widerspricht der Annahme" (11[245]). Each of the five premises is needed, with a countermodel for each (`permanent_condition_without_…`). Thomson's heat death is the motivating example, not something modelled: uniform temperature alone is not thermodynamic equilibrium, and a model would need the relevant gradients and the impossibility of extracting work. Nothing here models that, and whether Nietzsche's argument answers Thomson is an open problem. None of this says heat death is physically impossible. That would need premises about our universe; even granted them, a great year could be immensely long; and Poincaré's approximate recurrence (Tier 3) does not give the result. The answers behind the chain were worked out by MARKUS-LEARNING and formalized with Claude.

**The infinite past does real work.** With only an infinite future, a finite world may have a first stretch that never comes back. With an infinite past there is no first stretch, so *every* moment returns. Nietzsche's remark that a final state "would already have been reached" (11[190]: "if standstill were possible, it would have happened") uses the same premise.

**The stronger claim fails.** In the 1888 note published as *The Will to Power* §1066, Nietzsche says that every *possible* combination of the world's force must occur, infinitely often. The six premises do not give this: `possible_states_need_not_occur` is a world with three possible states that only ever alternates between two. A further premise does give it: the law must lead from every possible state to every other (`every_possible_state_recurs`). But that premise is too strong to be an interesting repair. With it, a fixed force and an infinite future suffice, and the other four premises are not needed, because the law alone forces the world through a single cycle of all its states. Nothing in his notes argues for it, and the weakest premise that would rescue his claim is an open question. His notes are themselves divided here: in 11[245] he claims only that all *actual* states must already have had their like, and adds that, since equilibrium is thinkable but has not occurred, "the number of possibilities is greater than that of actualities". That weaker claim is exactly what the six premises give.

**Exact and approximate return are different claims.** With finitely many states, return is exact. With a continuum of states it is generally only approximate, and Poincaré's theorem has its own conditions. The note on [kinds of recurrence](docs/KindsOfRecurrence.md) lists the senses of "return" proved here and which imply which.

**What Lean cannot settle.** The premises are claims about the physical world. Lean checks that the conclusion follows from them, not that they are true. It cannot say whether the universe is finite, whether time had a beginning, or whether nature is deterministic. It also has nothing to say about eternal recurrence as an ethical test, the question in *The Gay Science* §341 of whether you could will your life to repeat. That question does not depend on the physics.

**Modelling choices.** Nietzsche's notes leave some things open that a formal model has to fix. Each choice rests on his words, quoted in [`Argument.lean`](EternalRecurrence/Argument.lean):

- *A state is a total arrangement*, his "Gesammtlage aller Kräfte" (11[202]): the whole world at one moment.
- *Time counts successive arrangements, not seconds.* In 11[245] all becoming moves "in the repetition of a determinate number of perfectly identical states". A history that keeps a force with finitely many admissible arrangements cannot change continuously, given that distinct arrangements are separated in a topology on the states, which is a formal assumption: that much is proved ([`ContinuousTime.lean`](EternalRecurrence/ContinuousTime.lean), `finite_admissible_world_cannot_flow`). That it moves in ticks, by jumps of finite, positive duration with a positive lower bound, is assumed; the module lists the alternatives and their status.
- *Force is one quantity per state.* The model uses only that the world's amount of force is fixed.
- *The law is necessity, not a law of nature.* In *The Gay Science* §109 there are no laws in nature, "only necessities". The rule `f` says only that the present state fixes the next.
- *The law is autonomous, and that is a formal assumption.* Determinism alone constrains nothing: every history follows some law that may depend on the moment (`every_history_has_time_dependent_law`). The premise is that the same state always has the same successor. Nietzsche describes necessary succession between moments (11[148], 11[202]: *direct*); that the law is autonomous is a *formal assumption* those passages motivate; whether he meant to exclude every law that depends on time is *open*, since 11[202]'s "die Zeit, in der das All seine Kraft übt" leaves room for one. Without autonomy, three states that change at every step need not recur (`needs_autonomy`). And what counts as the complete state matters: with an unbounded clock in the state the law is autonomous but nothing recurs (`autonomy_by_clock_has_infinitely_many_states`); with a law that depends on time only periodically, recurrence survives (`great_year_of_periodic_time_dependence`).

Time moves in whole ticks everywhere except the continuous-time wheels of Tier 2 and the clock time of `ContinuousTime.lean`. Tiers 2 and 3 drop the finiteness of the state space, not the ticks. Every main theorem carries a docstring saying how its Lean statement matches the informal claim and where it is narrower.

## Run it

You need [elan](https://github.com/leanprover/elan), the Lean version manager. It reads `lean-toolchain` and installs the right Lean by itself.

```bash
git clone https://github.com/MARKUS-LEARNING/eternal-recurrence.git
cd eternal-recurrence
lake exe cache get
lake build
```

`lake exe cache get` downloads prebuilt Mathlib (the project folder grows to about 7.5 GB). Without it, `lake build` compiles Mathlib from source, which takes hours. "Build completed successfully" means every proof was checked.

Tier 0 needs no Mathlib. Run inside the project folder, this checks it in about a second:

```bash
lean EternalRecurrence/Tier0.lean
```

Versions: Lean `v4.36.0`, Mathlib `v4.36.0` (commit `fc4f59e5`), both stable releases.

## Layout

```
EternalRecurrence.lean         imports everything below
EternalRecurrence/
  Tier0.lean                   from scratch, core Lean only
  Tier1.lean                   any finite world
  Argument.lean                Nietzsche's premises, one by one
  Tier2.lean                   Simmel's wheels on the circle
  Tier3.lean                   Poincaré recurrence
  Tier4.lean                   worlds run by chance
  Tier5.lean                   quantum recurrence
  Tier6.lean                   one theorem under the tiers: a relation the law preserves
  Equilibrium.lean             standstill vs constant macrostate; no permanent condition reached
  Oscillator.lean              a mass on a spring: exact return with infinitely many states
  ContinuousTime.lean          clock time: what ticks assume, Zeno, recurrence in clock time
  Audit.lean                   the axiom audit commands
  Axioms.lean                  tests what each theorem rests on
docs/Premises.md               each premise beside Nietzsche's words; rival readings
docs/TextualFoundations.md     each premise's passages, in context, and what they establish
docs/ClaimRegister.md          every headline theorem's hypotheses, with their status
docs/OnceForAll.md             Augustine's rival picture, and the premise where it parts from Nietzsche's
docs/QuantumRecurrence.md      the quantum story in words
docs/KindsOfRecurrence.md      the senses of "return", and which imply which
docs/AxiomReport.txt           every declaration and the axioms it rests on
scripts/                       the coverage check, the axiom report, the quotation check, the site build
site/                          the guided abstract, published to GitHub Pages
test/AuditFixture/             modules the axiom audit must reject
.github/workflows/lean.yml     rebuilds everything on each push
.github/workflows/pages.yml    publishes site/ with the current claim register and axiom report
```

**Names.** Tier 0 is kept byte-for-byte as first written, so its names (`orbit`, `eternal_recurrence`, …) sit outside any namespace, and its two `#print axioms` lines print on every build. Everything else lives in the `EternalRecurrence` namespace and follows [Mathlib's naming conventions](https://mathlib.org/contribute/naming.html), except the premise-dropping theorems in `Argument.lean` (`needs_fixed_force`, …), which are named for the reader. Renamed theorems keep their old name as a deprecated alias for a while.

New to Lean? Read `Tier0.lean` first, then `Argument.lean`. A `theorem` line states the claim, and everything after `:=` is the proof. You can understand the project by reading only the comments and the claims. Each headline theorem's comment ends in five fields: what it shows, what it does not show, its hypotheses, its textual status and any physical correspondence.

## Axioms

Lean reports every axiom a proof uses. An unfinished proof would show `sorryAx`. None does. [`Axioms.lean`](EternalRecurrence/Axioms.lean) makes these lists part of the build, so a change breaks it. The listings cover the headline theorems. A global audit ([`Audit.lean`](EternalRecurrence/Audit.lean)) covers every declaration in every module, helper lemmas and definitions included. For each it walks the whole dependency closure, through Mathlib and Lean's core, and allows only the three axioms below. A `sorry`, or an axiom declared anywhere and used even indirectly, fails the build. So the audit establishes that every project declaration depends only on those three axioms, through its whole dependency closure; it does not establish that the project uses no axioms. It closes a gap the other two checks leave open. `lake build --wfail` fails on any unfinished proof, and CI replays every declaration through Lean's kernel with `leanchecker`, separately from the elaborator that produced it (the same kernel, not an independent implementation); both accept a declared axiom as legitimate.

Three further checks run in CI. [`scripts/check_module_coverage.py`](scripts/check_module_coverage.py) finds every tracked source module and every source module on disk that git does not ignore, and fails unless the audit environment and the root import each one; it also compiles an audit of exactly the modules it found. A probe module, written into the CI workspace where git does not ignore it and referenced nowhere, must make it fail. The fixtures in [`test/AuditFixture`](test/AuditFixture) plant an axiom in one module and a `sorry` in another; the audit must catch both in a third module that only imports them. And [`docs/AxiomReport.txt`](docs/AxiomReport.txt) lists every declaration with the axioms in its closure; CI regenerates it and fails if the committed copy differs, so any change to what a proof rests on shows up in review.

The three axioms are Lean's standard ones: `propext` (equivalent statements are equal), `Classical.choice` (one can pick an element from any nonempty type) and `Quot.sound` (equivalent things become equal in a quotient). The three Tier 0 theorems do not use `Classical.choice`, so they need neither the axiom of choice nor the law of excluded middle.

<details>
<summary><code>#print axioms</code> output for every headline theorem</summary>

```
'eternal_recurrence' depends on axioms: [propext, Quot.sound]
'simmel_wheels_never_realign' depends on axioms: [propext, Quot.sound]
'counting_never_returns' depends on axioms: [propext, Quot.sound]
'EternalRecurrence.eternal_recurrence_fintype' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.this_very_moment_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.every_state_returns_iff_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.transient_never_returns' depends on axioms: [propext, Quot.sound]
'EternalRecurrence.Argument.nietzsche_argument' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.countless_times' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.needs_fixed_force' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.needs_finite_arrangements' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.recurrence_without_finite_arrangements' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.needs_infinite_past' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.needs_infinite_future' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.needs_autonomous_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.every_history_has_time_dependent_law' does not depend on any axioms
'EternalRecurrence.Argument.two_states_never_at_rest_period_two' depends on axioms: [propext]
'EternalRecurrence.Argument.needs_autonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.autonomy_by_clock_has_infinitely_many_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.great_year_of_periodic_time_dependence' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.actual_subset_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.needs_still_moving' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.possible_states_need_not_occur' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.every_possible_state_recurs' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.every_possible_state_occurs' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.rest_without_fixed_force' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.rest_without_finite_arrangements' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.returns_without_still_moving' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.great_year_without_infinite_future' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.never_at_rest_without_infinite_future' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.returns_backward_forever' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.great_year_of_finite_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.finite_states_of_great_year' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.great_year_iff_finite_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.finite_states_need_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.finite_states_need_infinite_past' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.premises_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Argument.great_year_iff_finite_states_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.finite_world_cannot_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.finite_admissible_world_cannot_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.finite_level_in_flowing_space' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.finite_world_can_flow_without_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.infinitely_many_states_can_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.no_zeno' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.clock_period_of_repeating_durations' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.clock_recurrence_of_lawful_tempo' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.clock_needs_repeating_durations' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.zeno_without_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.ContinuousTime.infinite_time_one_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.standstill_is_permanent' does not depend on any axioms
'EternalRecurrence.Equilibrium.macro_constant_is_permanent' does not depend on any axioms
'EternalRecurrence.Equilibrium.macro_constant_of_standstill' does not depend on any axioms
'EternalRecurrence.Equilibrium.never_at_rest_compatible_with_constant_macrostate' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.state_condition_always_of_permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.great_year_of_first_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.no_permanent_condition_from_present_absence' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.permanent_condition_without_finite_arrangements' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.permanent_condition_without_fixed_force' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.permanent_condition_without_infinite_past' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.permanent_condition_without_infinite_future' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.permanent_condition_without_autonomous_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Equilibrium.observable_great_year' depends on axioms: [propext]
'EternalRecurrence.Equilibrium.observable_great_year_without_micro' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.sqrt_two_wheels_never_realign' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.irrational_sqrt_iff_no_square_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.irrational_wheel_never_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.rational_wheel_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.wheels_never_realign' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.wheels_never_repeat' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.three_wheels_never_realign' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.irrational_wheel_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.poincare_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.poincare_recurrence_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.wheels_return_approximately' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.sqrt_two_wheels_return_approximately' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.three_wheels_return_approximately' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.markov_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.markov_chain_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.swap_chain_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.quantum_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.great_year_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.great_year_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.great_years_iff_totallyBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.approximate_great_year' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.lossless_of_infinite_past' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.compact_world_without_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.finite_iff_every_lawful_history_recurs' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.OneTheorem.quantum_great_year' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.flow_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.energy_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.flow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.flow_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.flow_clock_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.energy_level_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.orbit_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.sampled_great_year_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.sampled_no_great_year_of_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
'EternalRecurrence.Oscillator.oscillator_recurrence_without_finite_arrangements' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Glossary

| Term | Meaning here | Where the word comes from |
|---|---|---|
| **Recurrence** | Coming back to a state. | Latin *recurrere*, "to run back". Arabic عود *ʿawd*, "return"; eternal recurrence is العود الأبدي *al-ʿawd al-abadī*. |
| **Orbit** | The sequence of states reached from a start. | Latin *orbita*, "wheel track". Arabic مدار *madār*, from the root *d-w-r*, "to turn". |
| **Number** | A quantity. Here mostly whole numbers (`ℕ`, `ℤ`) and real numbers (`ℝ`). | Latin *numerus*. Arabic عدد *ʿadad*, from *ʿadda*, "to count". |
| **Pigeonhole principle** | More items than boxes means some box holds two. | The holes are the compartments of a desk. German *Schubfachprinzip*, "drawer principle". |
| **Bijection** | A rule that pairs things off exactly, so it can be run backwards. | Latin *bi-*, "two", and *iacere*, "to throw". Arabic تقابل *taqābul*, "facing one another". |
| **Irrational** | Not a ratio of whole numbers. | Latin *ir-*, "not", and *ratio*. Greek *alogos*, "without ratio, unspeakable", became Arabic أصم *aṣamm*, "deaf", then Latin *surdus*, hence the English *surd*. |
| **Dense** | Coming arbitrarily close to every point. | Latin *densus*, "thick, crowded". |
| **Measure** | A consistent way to assign size: length, volume or probability. | Latin *mensura*. Arabic قياس *qiyās*, "measuring", which also means reasoning by analogy. |
| **Measure-preserving** | A rule that moves states around without changing total size. | As above. |
| **Ergodic** | A system that cannot be split into two separate parts of positive size. Irrational rotation is one. No theorem here uses the word; it is listed for context. | Coined by Ludwig Boltzmann, usually traced to Greek *ergon*, "work", and *hodos*, "path". |
| **Markov chain** | A random process whose next state depends only on the present one. | After Andrey Markov (1856–1922). Arabic سلسلة *silsila*, "chain". |
| **Proof** | An argument in which every step can be checked. | Latin *probare*, "to test". Arabic برهان *burhān*, "demonstration". |
| **Algebra** | Calculating with symbols that stand for numbers or other objects. | Arabic الجبر *al-jabr*, "restoring", from the title of al-Khwārizmī's book. |

## Sources

- Friedrich Nietzsche, notebooks of 1881, fragments 11[190], 11[202] and 11[245] (KSA 9). In the digital critical edition, eKGWB, they are `NF-1881,11[190]`, `NF-1881,11[202]` and `NF-1881,11[245]` ([notebook 11 on Nietzsche Source](http://www.nietzschesource.org/texts/eKGWB/NF-1881,11)). The German text is also on [Projekt Gutenberg](https://projekt-gutenberg.org/authors/friedrich-wilhelm-nietzsche/books/fragmente-anfang-1880-bis-sommer-1882-band-3/chapter/12).
- Nietzsche, note 14[188] of spring 1888 (KSA 13, p. 374; eKGWB `NF-1888,14[188]`, [notebook 14 on Nietzsche Source](http://www.nietzschesource.org/texts/eKGWB/NF-1888,14)), published as *The Will to Power* §1066 (tr. Kaufmann and Hollingdale, 1968). Version 0.2.0 of this project wrongly gave this note as 38[12] of 1885.
- Nietzsche, note 36[15] of June–July 1885 (KSA 11; eKGWB `NF-1885,36[15]`, [notebook 36 on Nietzsche Source](http://www.nietzschesource.org/texts/eKGWB/NF-1885,36)), published as *The Will to Power* §1062.
- Nietzsche, *The Gay Science* §341 (1882), the published, hypothetical form of the thought, and §109, on necessity rather than laws of nature (eKGWB `FW`, [on Nietzsche Source](http://www.nietzschesource.org/texts/eKGWB/FW)).
- Nietzsche, *Thus Spoke Zarathustra* III, "The Convalescent" (1884), for the "great year of becoming" (eKGWB `Za-III`, [on Nietzsche Source](http://www.nietzschesource.org/texts/eKGWB/Za-III)).
- Rudolf Clausius, "Über verschiedene für die Anwendung bequeme Formen der Hauptgleichungen der mechanischen Wärmetheorie", *Annalen der Physik und Chemie* 125 (1865), 353–400. William Thomson, "On a Universal Tendency in Nature to the Dissipation of Mechanical Energy", *Philosophical Magazine* 4 (1852), 304–306.
- Augustine, *The City of God* XII.13, against the cycles of the philosophers: [docs/OnceForAll.md](docs/OnceForAll.md) sets him beside `permanent_condition_without_infinite_past`.
- Each premise beside Nietzsche's words, with KSA citations and the rival readings (Löwith, Danto, Soll, Magnus, Nehamas, Clark, Loeb): [docs/Premises.md](docs/Premises.md).
- Related work: Paul E. Oppenheimer and Edward N. Zalta, "A Computationally-Discovered Simplification of the Ontological Argument", *Australasian Journal of Philosophy* 89 (2011), 333–349; Christoph Benzmüller and Bruno Woltzenlogel Paleo, "Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers", *ECAI 2014*, Frontiers in Artificial Intelligence and Applications 263, 93–98, [doi:10.3233/978-1-61499-419-0-93](https://doi.org/10.3233/978-1-61499-419-0-93).
- Secondary literature: Neil Sinhababu, [*Nietzsche on the Eternal Recurrence*](https://doi.org/10.1017/9781009443180) (Cambridge Elements, 2024), a recent survey; Paul S. Loeb, *The Death of Nietzsche's Zarathustra* (Cambridge University Press, 2010), a reading of the eternal recurrence in *Thus Spoke Zarathustra*; Joe Krueger, "Nietzschean Recurrence as a Cosmological Hypothesis", *Journal of the History of Philosophy* 16 (1978), 435–444.
- Georg Simmel, *Schopenhauer und Nietzsche: Ein Vortragszyklus* (Leipzig: Duncker & Humblot, 1907), lecture VIII, footnote on pp. 250–251: three equal wheels on one axle, the second turning twice as fast as the first and the third at 1/π of the first's speed. Simmel only checks the moments when the first wheel has made whole turns; `three_wheels_never_realign` covers every moment. Walter Kaufmann, *Nietzsche: Philosopher, Psychologist, Antichrist* (4th ed., Princeton University Press, 1974), gives the example in English. The 1 : √2 pair is a simplification made for this project.
- Henri Poincaré, "Sur le problème des trois corps et les équations de la dynamique", *Acta Mathematica* 13 (1890), 1–270.
- P. Bocchieri and A. Loinger, "Quantum Recurrence Theorem", *Physical Review* 107, 337–338 (1957), [doi:10.1103/PhysRev.107.337](https://doi.org/10.1103/PhysRev.107.337).
- [Mathlib](https://github.com/leanprover-community/mathlib4), the Lean community's mathematical library.

The proofs were written with Claude and checked by Lean. The argument settling the two infinite-future cells (`great_year_without_infinite_future`, `never_at_rest_without_infinite_future`) was worked out by MARKUS-LEARNING and formalized with Claude, as were the window argument in `great_year_iff_finite_states` and the answers behind `ContinuousTime.lean` and `no_permanent_condition_from_present_absence`.

## Citing

Every release is archived on [Zenodo](https://zenodo.org). To cite the project in general, use the DOI [10.5281/zenodo.25139608](https://doi.org/10.5281/zenodo.25139608), which always points to the newest version. GitHub's "Cite this repository" button gives the same in standard formats.

## License

[Apache 2.0](LICENSE), the same license as Mathlib.
