# Changelog

## Unreleased

- **Tier 6: one theorem under the tiers** (`Tier6.lean`, namespace `OneTheorem`). `great_year_of_relation` replaces "the same state" by any relation the law preserves, and bounds the period by the number of boxes that sort the states.
  - Cases: `great_year_le_card` (finite worlds), `dirichlet` (Dirichlet's simultaneous approximation theorem, until now listed as not formalized), `approximate_great_year` and `quantum_great_year` (one period for every moment).
  - Around it: `great_years_iff_totallyBounded`, `lossless_of_infinite_past`, `compact_world_without_recurrence`, `finite_iff_every_lawful_history_recurs`.
  - The ingredients are known, and the README's table says so row by row.

- **Augustine's rival picture.** New note `docs/OnceForAll.md`: *The City of God* XII.13 beside `permanent_condition_without_infinite_past`. Denying the infinite past alone leaves room for events that happen once and a condition that lasts for good. No Lean changes.

- **A guided abstract on GitHub Pages** (`site/`). A visual, interactive tour of the project: the premise switchboard (every combination of the six premises, each answer named by its theorem), a finite world's loop, the autonomy countermodel, possible, admissible and actual states, Simmel's wheels with Poincaré's near returns, the sampled oscillator, clock time and equilibrium, the claim register, and the checks. The page reads the claim register and the axiom report from the repository at build time, loads nothing from other sites, and its German quotations are covered by `scripts/check_quotes.py`. `og.png` is the social card, rendered from `site/card.html`.

- **PR F: premise 2 and continuous paths.** Corrections from an outside review.
  - `finite_admissible_world_cannot_flow`: the continuous-time result stated on premise 2 as the model states it, finitely many arrangements at the world's force, for a history that keeps that force. `finite_world_cannot_flow` assumed a finite state space, which is stronger; the earlier wording, that finitely many separate arrangements rule out continuous change, did not follow from premise 2 alone.
  - `finite_level_in_flowing_space`: one level of the force finite, another infinite, and a world flowing at the infinite level. Premise 2 is weaker than a finite state space.
  - `finite_world_can_flow_without_separation`: in Sierpiński space two states allow a continuous history that changes. The separation of arrangements (a `T1Space`) is now classed as a formal assumption, motivated by 11[202] but not read from it.
  - Textual status of `no_permanent_condition_from_present_absence`: 11[245] is a direct statement about an equilibrium of force; its use for any condition of the arrangement is a textual inference. Now consistent in the docstring, register and foundations note.
  - "Nietzsche's picture of becoming is one of steps" is qualified as a reading. The bounded/unbounded clock boundary is limited to the clock construction. Headings for `great_year_iff_finite_states` carry its hypotheses. The coverage check is described as covering tracked modules and modules git does not ignore.

- **The harmonic oscillator.** New comparison module `Oscillator.lean`, the physical counterpart of `recurrence_without_finite_arrangements`. A unit mass on a spring, with its motion written out, since Mathlib has no Hamiltonian flows.
  - `flow_solves`, `energy_flow`, `flow_add`, `flow_periodic`, `flow_clock_periodic`: the motion solves Newton's equation, conserves energy, obeys an autonomous law, and returns exactly in clock time.
  - `energy_level_infinite`, `orbit_infinite`: infinitely many states of each positive energy, passed through continuously (the second uses `finite_world_cannot_flow`).
  - `sampled_great_year_of_rational`, `sampled_no_great_year_of_irrational`: observed at ticks, a great year with finitely many actual states if the tick is a rational fraction of the period, and neither if it is irrational.
  - `oscillator_recurrence_without_finite_arrangements`: observed at half-turns, every premise but finitely many arrangements, and the whole conclusion.
  - Not a claim about Nietzsche's world: one degree of freedom, a comparison, and no replacement for his premise 2.

- **PR E: claim status and textual foundations.**
  - One claim-status vocabulary throughout `docs/` and the docstrings: direct textual statement, textual inference, formal assumption, proved consequence, physical correspondence, open problem. `docs/Premises.md` moves from "Interpretive" and "Proved" to it.
  - New `docs/ClaimRegister.md`: every headline theorem (60 rows) with each hypothesis and its status, the conclusion, and any physical correspondence (default none).
  - New `docs/TextualFoundations.md`: for each premise, conclusion and concept, the passage, German, translation, neighbouring fragments, what it supports, what it does not establish, the Lean definition and the status. The 1881 notebook argument is kept apart from the later notebooks (36[15], 14[188]), which are cited only as later evidence, and from the published works.
  - Every headline theorem's docstring ends in five fields: *What it shows*, *What it does not show*, *Hypotheses*, *Textual status*, *Physical correspondence*. Tier 0 stays byte-identical; its rows are in the register only.
  - The README's results are split into "The notebook argument" (Tiers 0–1, `Argument`, `ContinuousTime`, `Equilibrium`) and "Comparisons" (Tiers 2–5), each comparison introduced as a different question from Nietzsche's. Tier 5 notes that a finite-dimensional Hilbert space still has a continuum of possible states.
  - New `scripts/check_quotes.py`: every German quotation in the repository is checked against saved eKGWB pages. It found two misquotes, both now corrected: 11[148] has "dem Augenblick", not *der*; 11[245] reads "es bewegt sich alles Werden in der Wiederholung", in that order.
  - `LawConnectsAllStates` now notes 14[188] (1888), which states something close to it as a consequence: later evidence, not a settlement of the 1881 argument.

- **PR D: what ticks assume.** `ContinuousTime.lean` no longer says the ticks are forced by Nietzsche's finite count. Finitely many separate arrangements rule out continuous change; the tick model adds three assumptions of its own (jumps; finite, positive durations; a positive lower bound). The module, README and `docs/Premises.md` list six ways a world could move, each with its status.
  - `zeno_without_lower_bound`: durations `2⁻ⁿ` that depend on the occurrence, not the arrangement. Two states and an autonomous law, yet the transition times converge to `c 0 + 2` and do not cover clock time. No duration function of the state fits.
  - `infinite_time_one_transition`: infinite clock time with a single transition, which no covering sequence of finite, strictly increasing spans that changes at every step can describe. Infinite time does not give infinitely many completed transitions; this is not a failure of the infinite past.
  - `no_zeno` now says it assumes its lower bound; `clock_recurrence_of_lawful_tempo` says the bound follows there, from a lawful tempo and finitely many states.

- **PR A: autonomy, the clock, and three kinds of state.** Breaking rename: premise 5 `Deterministic` is now `AutonomousLaw`, and `needs_determinism` is now `needs_autonomous_law`. The old names remain as deprecated aliases for one release.
  - `TimeDependentLaw` and `every_history_has_time_dependent_law`: determinism with a law that may depend on time constrains no single history, so the premise's content is autonomy.
  - `needs_autonomy`: three states, a fixed force, all of time, change at every step and a time-dependent law, with no recurrence. `two_states_never_at_rest_period_two`: three states are the fewest.
  - `autonomy_by_clock_has_infinitely_many_states` and `great_year_of_periodic_time_dependence`: an unbounded clock in the state gives autonomy and destroys recurrence; a periodic one keeps it.
  - `Admissible`, `Actual`, `actual_subset_admissible`: possible, admissible and actual states named and kept apart. `FiniteArrangements` is restated with `Admissible`, with the same content.
  - Premise 5's status is split three ways: necessary succession is a direct textual statement; autonomy is a formal assumption with textual motivation; excluding every law that depends on time is an open problem.

- **Audit coverage.** `scripts/check_module_coverage.py` discovers every Lean source module under `EternalRecurrence/` on the filesystem, tracked or not. It fails unless `Axioms.lean` (the audit environment) and the root each import every one, matched by exact `import` lines, and it compiles a generated file that imports exactly the discovered modules and runs the audit. CI runs it, plus a negative test: an untracked, unreferenced probe module must make it fail. Its first run found that the root did not import `Audit` directly; it now does.
- **Wording.** The README no longer calls `leanchecker` an independent proof checker: it replays declarations through the same kernel, separately from the elaborator. The audit is described as establishing that declarations use only the three standard axioms, not that the project uses none.

- **Global axiom audit.** New module `Audit.lean`; `#audit_axioms` in `Axioms.lean` runs it.
  - Every declaration in every project module, helper lemmas and definitions included, is checked through its whole dependency closure against `propext`, `Classical.choice` and `Quot.sound`. A `sorry`, or an axiom declared anywhere and used even indirectly, fails the build. `lake build --wfail` and `leanchecker` do not reject declared axioms, so this closes a gap in the trust boundary.
  - Negative tests in `test/AuditFixture`: an axiom planted in one helper module and a `sorry` in another must be caught in a third module that only imports them. CI builds them.
  - An audit trail, `docs/AxiomReport.txt`: every declaration with the axioms in its closure. CI regenerates it with `scripts/AxiomReport.lean` and fails if the committed copy differs.
- **Equilibrium.** New module `Equilibrium.lean`. It keeps three concepts apart: a mechanical standstill (`StandstillFrom`), a constant macrostate (`MacroConstantFrom`, for any coarse description `coarse : S → M`), and a permanent condition of the arrangement (`PermanentFrom`), which covers both. Which of these, if any, Nietzsche targets is left open, with the evidence and a confidence level for each passage (11[148], 11[150], 11[190], 11[245], 14[188]). Thomson's heat death is a motivating example and an open problem, not something modelled. The answers behind `state_condition_always_of_permanent` and `no_permanent_condition_from_present_absence` were worked out by MARKUS-LEARNING and formalized with Claude.
  - `never_at_rest_compatible_with_constant_macrostate`: `NeverAtRest` alone cannot tell a constant macrostate from a standstill. A four-state world, with a coarse description defined on every state that tells some states apart: the arrangement changes at every step, the macrostate never.
  - `standstill_is_permanent`, `macro_constant_is_permanent`, `macro_constant_of_standstill`: how the three concepts relate.
  - `state_condition_always_of_permanent`: with a great year, a condition of the complete arrangement that holds from some moment on holds at every moment. Stated for conditions of the state only.
  - `great_year_of_first_five`, `no_permanent_condition_from_present_absence`: under the first five premises, a condition that fails now is never established for good. Not a claim that heat death is physically impossible.
  - One countermodel for each premise (`permanent_condition_without_fixed_force`, `…_finite_arrangements`, `…_infinite_past`, `…_infinite_future`, `…_autonomous_law`), each marked in `docs/Premises.md` as physically meaningful, illustrative, or merely consistent.
  - `observable_great_year`, `observable_great_year_without_micro`: returns of the arrangements give returns of every quantity read off them, not conversely.
  - Every theorem in the module states what it shows, what it does not show, its hypotheses, its textual status and its physical correspondence.
  - The README and `docs/Premises.md` no longer say that "never at rest" denies heat death.
  - Revised before release (PR B): an earlier draft used a vacuous constant "temperature" and named theorems after equilibrium (`never_at_rest_compatible_with_equilibrium`, `no_permanent_equilibrium_from_non_equilibrium`, `permanent_equilibrium_without_…`). Those names were never released, so no deprecated aliases are kept.
- **Sufficient, not necessary.** `recurrence_without_finite_arrangements`: finitely many possible arrangements suffice for the conclusion, given the other premises, but are not necessary for it. `needs_finite_arrangements` is now documented as showing the premise is needed for Nietzsche's deduction only.

## 0.6.0 (2026-12-13)

- **Continuous time.** New module `ContinuousTime.lean`. The answers behind it were worked out by MARKUS-LEARNING and formalized with Claude.
  - `finite_world_cannot_flow`: a world of finitely many separate states cannot change continuously, so its becoming comes in steps. `infinitely_many_states_can_flow`: Simmel's wheel shows the finiteness is needed.
  - `no_zeno`: if no arrangement lasts less than a fixed time, infinitely many arrangements take infinitely long.
  - `clock_period_of_repeating_durations`: arrangements with a great year and repeating durations recur exactly in clock time. `clock_recurrence_of_lawful_tempo`: finitely many states, a law and a tempo fixed by each arrangement give both no Zeno and exact recurrence in clock time.
  - `clock_needs_repeating_durations`: if the tempo slows once, the arrangements recur but the clock does not. Nietzsche does not state this premise; it holds if the total arrangement includes its tempo.
- **Fidelity.** Every claim in the new module is tied to Nietzsche's text or marked interpretive.
  - Separateness of arrangements rests on 11[202] ("zwei verschiedene Gesammtlagen [können] nichts Gleiches haben").
  - The model's assumption that every arrangement ends is named; it is his "never at rest" in clock time (36[15]) and supports his inference from infinite time to infinitely many states (11[202]).
  - MARKUS-LEARNING's distinction between a return of kind and a return in clock time is credited and tied to the doctrine's name, "Die Wiederkunft des Gleichen" (11[141]).
  - Formulations that are the project's own, not Nietzsche's, are labelled as such.
- The README, `docs/Premises.md` and the CI checker list cover the new module.

## 0.5.0 (2026-12-13)

- **The great year is exactly a finite world.** `great_year_iff_finite_states`: with an infinite past and a fixed law, one period brings every moment back if and only if the world only ever takes finitely many states. This is Nietzsche's "repetition of a determinate number of perfectly identical states" (11[245]). The new direction, `finite_states_of_great_year`, is a window argument worked out by MARKUS-LEARNING and formalized with Claude; it needs only the infinite past.
- **Both hypotheses are needed.** `finite_states_need_law` and `finite_states_need_infinite_past` give worlds with two states and no great year, one without a law and one with time starting at a first moment.
- **No vacuous premises.** `premises_consistent`: all six premises hold together in one world, and there the conclusion holds. `great_year_iff_finite_states_nonvacuous`: the equivalence's hypotheses hold both in a world with a great year and in one without.
- **Exact or approximate return** is now a headline section of the README, setting the finite-state theorems beside Simmel's wheels, Poincaré and the quantum theorem.
- **The ledger marks each entry.** In `docs/Premises.md` every row is marked *interpretive* (a reading of Nietzsche's words, open to argument) or *proved* (checked by Lean). Löwith (1935) and Soll (1973) are added to the rival readings.
- **Cosmology.** The quantum note says that whether recurrence applies to our universe is open, citing Dyson, Kleban and Susskind (2002).
- **Premises 1 and 2, isolated.** `finite_states_of_force` shows their only use is to make the world's states finitely many. `great_year_of_finite_states` is the v0.3.0 proof stated for finitely many states, and `great_year_without_infinite_future` is now a corollary of it. Its statement is unchanged.

## 0.4.1 (2026-12-13)

- **The premises against the text.** New note [docs/Premises.md](docs/Premises.md): each premise and each part of the conclusion beside Nietzsche's German, with translation and KSA citation; the interpretive choices and the words that support each; where his inferences fail; how 11[245] already claims only that *actual* states recur; its argument from chance and Tier 4; the thermodynamics he answered; and the rival readings (Danto, Magnus, Nehamas, Clark, Loeb, Simmel), with where this project stands among them.
- **Related work.** The README places the project beside earlier formalizations of philosophical arguments: Oppenheimer and Zalta on Anselm (2011), Benzmüller and Woltzenlogel Paleo on Gödel (2014).
- **Tier 4.** Removed the `[IsProbabilityMeasure μ]` instance argument that duplicated the `isProbability` field of `IsMarkovChain`. The proofs now take it from the chain, so each theorem assumes it once.

## 0.4.0 (2026-12-13)

- **A narrower second premise.** `FiniteArrangements` now asks only that the amounts of force the world actually has be arranged in finitely many ways, as in 11[202] ("of this force"). Before, it asked this of every possible amount. Every theorem now assumes less, so each covers more worlds; the premise table is unchanged. MARKUS-LEARNING chose to keep it a separate premise from the fixed quantity of force, so that the gap between the two (Simmel's objection) stays visible.
- **Fidelity to Nietzsche's words.** Every premise and every part of the conclusion in `Argument.lean` now quotes the German of the fragment it formalizes, with a translation, checked against the eKGWB: 11[190], 11[202], 11[245] and 14[188], *The Gay Science* §109 and *Thus Spoke Zarathustra* III. The module docstring and the README list the model's interpretive choices with the words that support each: a state is a total arrangement ("Gesammtlage"); moments count successive arrangements, not seconds (11[245]); force is one quantity; the law is necessity, not a law of nature (§109).
- **Scope.** The README now says the project reconstructs the argument in the notebooks, read alongside the published works; it makes no claim about Nietzsche's doctrine.
- **Context.** The README sets the premises against the thermodynamics Nietzsche was answering: Clausius's two laws, and Thomson's heat death, which 14[188] names. It also notes that 11[245] itself claims only that *actual* states recur, which is what the premises give.
- **Breaking change.** `FiniteArrangements` now takes the moments and the history as well: `FiniteArrangements T w force`. `finiteArrangements_of_forall` turns the old premise into the new one.

## 0.3.0 (2026-12-13)

The premise table is complete.

- **The two open cells are settled.** Without an infinite future, the great year and "never at rest" still follow: `great_year_without_infinite_future` (from four premises) and `never_at_rest_without_infinite_future`. The argument was worked out by MARKUS-LEARNING and formalized with Claude.
- **Smallest premise sets.** Each conclusion now has a single smallest set of premises that gives it, which settles all 64 combinations of the six premises. The infinite future is needed only for "returns forever".
- **Backward returns.** `returns_backward_forever`: with an infinite past, a great year also runs backwards, so if time stops, the last moments repeat earlier ones.
- **Sources.** The new results are tied to Nietzsche's notebooks 11[190], 11[245] and 36[15] (*The Will to Power* §1062), checked against eKGWB; 36[15] is added to the sources. The README notes that the past/future asymmetry comes from the law running forward.
- **README.** "Follows from exactly these" corrected; `every_possible_state_occurs` added to the results table; the description of Loeb (2010) made more cautious.

## 0.2.3 (2026-12-13)

Changes from a third outside review.

- **README.** The results table has a new column saying where each result comes from: classical mathematics, or this project's model of Nietzsche's argument. A paragraph says what is new here and what is not.
- **Kinds of recurrence.** A new note, [`docs/KindsOfRecurrence.md`](docs/KindsOfRecurrence.md), separates the senses of "return" proved here and shows which imply which, with the counterexample for each implication that fails.
- **Simmel.** The three-wheel example is now cited from Simmel's own book (1907, pp. 250–251), checked against the 1907 printing, rather than through Kaufmann.
- **Toolchain.** The project now builds on the stable releases Lean v4.36.0 and Mathlib v4.36.0 instead of the release candidate v4.37.0-rc2. On this toolchain the three Tier 0 theorems no longer depend on `Classical.choice`, and the axiom guard records that.
- **CI.** The independent check with `leanchecker` now runs one module at a time. On v4.36.0, checking the root module also replays every submodule at once and runs out of memory on GitHub's machines.
- **Argument.** `NeverAtRest` explains that "rest" means a world that has stopped changing, not physical equilibrium.

## 0.2.2 (2026-12-12)

Follow-up fixes from a second outside review.

- **README.** The summary now says the conclusion includes "never at rest", which is what makes every premise needed.
- **Argument.** `every_possible_state_occurs` no longer assumes a fixed quantity of force; the law and an infinite future suffice. A shared helper, `run_forward`, replaces two copies of the same induction. The note on how strong the extra premise is now says which amount of force it constrains.
- **Tier 4.** `IsMarkovChain` now requires a probability measure as one of its fields, so it can no longer hold for meaningless tables.
- **Tier 5 and the quantum note.** The title says "finite-dimensional case". The note explains that a global phase makes one wheel redundant physically, and the return-time bound is corrected to about `(2π/ε)ⁿ` ticks.
- **README.** Glossary entries completed; secondary literature (Sinhababu 2024, Loeb 2010, Krueger 1978) added to the sources.

## 0.2.1 (2026-12-12)

Corrections after an outside review. Three claims in 0.2.0 were wrong.

- **The premise table.** 0.2.0 marked "never at rest" as surviving when fixed force or finitely many arrangements is dropped, and called every cell a theorem. A single example world cannot show that something follows. New `rest_without_fixed_force` and `rest_without_finite_arrangements` show that the world may come to rest without either premise. New `returns_without_still_moving` proves that the great year and the returns do follow without "not yet at rest". Two cells, for the infinite future, are now marked open.
- **The extra premise.** `every_possible_state_recurs` and `every_possible_state_occurs` now assume only a fixed force, an infinite future and the law connecting all states. The other four premises were never needed, which shows how strong that law is. The documentation no longer presents it as a modest seventh premise.
- **The source of *The Will to Power* §1066.** It is note 14[188] of spring 1888 (KSA 13), not 38[12] of 1885.
- **Wording.** `poincare_recurrence_nhds` needs more than `poincare_recurrence`; Tier 5 assumes a finite-dimensional space of states; Tier 4's chains need fixed odds that let every state reach every other; `IsMarkovChain` is documented as meant for probability measures.
- **Checks.** `leanchecker` now covers every module, including Tier 0, `Axioms` and the root. The axiom guard adds `sqrt_two_wheels_never_realign` and the three new theorems. The weekly Mathlib job also checks Tier 0 on its own.
- **Citation.** The Zenodo DOI is in `CITATION.cff` and the README.

## 0.2.0 (2026-12-12)

Every claim in the documentation now matches what is proved, and the project follows Mathlib's conventions and style linters.

- **Argument.** Premise 1 is now a *fixed* quantity of force, as in fragment 11[202], instead of a bounded one. The conclusion is split into three parts (great year, returns forever, never at rest), and each dropped-premise theorem states which parts survive. New: Nietzsche's stronger claim that every possible state occurs, shown not to follow from the six premises, and shown to follow from a seventh.
- **Tier 1.** `eternal_recurrence_fintype` now gives the true tail length: moments in the tail never return. `exists_first_repeat` is renamed `exists_repeat`, since it need not find the first repeat.
- **Tier 2.** New `wheels_never_repeat`: no configuration occurs twice, not just the starting one.
- **Tier 3.** New `poincare_recurrence_nhds`, the "arbitrarily close to itself" form that the module description promised.
- **Tier 4.** The docstring no longer claims that random histories are aperiodic. New `swap_chain_periodic`: an irreducible chain that is exactly periodic.
- **Tier 5 and the quantum note.** The proof's route through compactness is described as it is. The return-time estimate is now Dirichlet's approximation theorem, stated as an upper bound. The theorems no longer ask callers for `CompleteSpace E`, which finite dimension already gives.
- **Names.** `simmel_wheels_return_approximately` is renamed `sqrt_two_wheels_return_approximately`, since Simmel's own example has three wheels (`three_wheels_return_approximately`). `sqrt_two_is_irrational` is deprecated in favour of Mathlib's `irrational_sqrt_two`. Old names remain as deprecated aliases.
- **Weaker assumptions.** `every_state_returns_iff_bijective`, `wheels_return_approximately` and `step_null` now ask for `Finite` rather than `Fintype`.
- **Style.** Mathlib's standard linters run on every build, and each file carries a standard header.
- **Sources.** Nietzsche's notes are cited by their critical-edition (eKGWB) identifiers, with fuller entries for Simmel and Poincaré.
- **CI.** Actions are pinned by commit hash and kept current by Dependabot. `leanchecker` re-checks every module. A weekly job builds against Mathlib's newest commit.
- **Citation.** `CITATION.cff` adds GitHub's "Cite this repository" button.

## 0.1.0 (2026-12-12)

First complete version. Lean v4.37.0-rc2, Mathlib v4.37.0-rc2.

- **Tier 0.** The original file in core Lean, unchanged: pigeonhole, eternal recurrence for `Fin n`, the counting world, and √2 by infinite descent.
- **Tier 1.** Any finite world. The tail-and-loop shape of history, exact return under a bijective rule, and a state that never returns.
- **Argument.** Nietzsche's six premises as separate hypotheses, the conclusion, and one counterexample for each premise dropped.
- **Tier 2.** Simmel's wheels on a real circle: exact return at rational steps only, and density at irrational ones.
- **Tier 3.** Poincaré recurrence, and approximate return for any finite set of wheels.
- **Tier 4.** Irreducible finite Markov chains visit every state infinitely often with probability 1, and such chains exist.
- **Tier 5.** Quantum recurrence for finite-dimensional systems.
- **Axioms.** Axiom lists of the headline theorems, tested on every build.
