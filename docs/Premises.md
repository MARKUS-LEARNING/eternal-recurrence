# The premises, against Nietzsche's text

This note sets each part of the formal argument in [`Argument.lean`](../EternalRecurrence/Argument.lean) beside the words of Nietzsche's that it formalizes. It covers the argument in his notebooks of 1881–1888, read alongside his published works. It makes no claim about whether the recurrence was his settled doctrine.

**Claim status.** Every entry is marked with one vocabulary, used throughout `docs/` and in the docstrings:

| Status | Meaning |
|---|---|
| Direct textual statement | the passage says it |
| Textual inference | a reasonable reading of the passage |
| Formal assumption | the model needs it, whether or not Nietzsche states it |
| Proved consequence | Lean verifies it from the hypotheses |
| Physical correspondence | an independently justified link to physics |
| Open problem | unresolved |

A direct textual statement is still put into Lean by a choice of formalization; [`TextualFoundations.md`](TextualFoundations.md) gives, for each premise, the passage in context, what it supports and what it does not establish. [`ClaimRegister.md`](ClaimRegister.md) gives, for each headline theorem, every hypothesis with its status. The proofs are only as faithful as the readings they start from.

**Citations.** Notebook fragments are cited by volume and fragment number in the *Kritische Studienausgabe* (KSA), the standard form, and by their identifier in the digital critical edition, eKGWB, on [Nietzsche Source](http://www.nietzschesource.org/). Published works are cited by section. The German follows the eKGWB, including Nietzsche's spelling. Translations are this project's own.

| Fragment | KSA | eKGWB |
|---|---|---|
| 11[190], 11[202], 11[245] (spring–autumn 1881) | KSA 9 | `NF-1881,11[190]` and so on |
| 36[15] (June–July 1885) | KSA 11 | `NF-1885,36[15]` |
| 14[188] (spring 1888) | KSA 13, p. 374 | `NF-1888,14[188]` |
| *The Gay Science* §§109, 341 (1882) | KSA 3 | `FW` |
| *Thus Spoke Zarathustra* III, "Der Genesende" (1884) | KSA 4 | `Za-III` |

## The six premises

| Premise | Lean | Nietzsche | Translation | Status |
|---|---|---|---|---|
| Fixed force | `FixedForce` | "Das Maaß der All-Kraft ist bestimmt, nichts „Unendliches“" (11[202]); "die Kraft ist ewig gleich" (11[202]); "bestimmte Größe von Kraft" (14[188]) | The measure of the all-force is determinate, nothing "infinite"; the force is eternally the same; a determinate quantity of force | Direct textual statement |
| Finitely many arrangements | `FiniteArrangements` | "die Zahl der Lagen Veränderungen Combinationen und Entwicklungen dieser Kraft … bestimmt und nicht unendlich" (11[202]); "eine berechenbare Zahl von Combinationen" (14[188]) | The number of positions, changes, combinations and developments of this force … determinate and not infinite; a calculable number of combinations | Direct textual statement. He presents it as following from premise 1; it does not (`needs_finite_arrangements`) |
| Infinite past | `InfinitePast` | "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen" (11[202]); "regressus in infinitum" (14[188]) | Up to this moment an infinity has already elapsed | Direct textual statement |
| Infinite future | `InfiniteFuture` | "die Zeit, in der das All seine Kraft übt, [ist] unendlich"; "ewig thätig" (11[202]) | The time in which the universe exerts its force is infinite; eternally active | Textual inference: he says time is infinite and the force eternally active |
| Autonomous law | `AutonomousLaw` | "die, welche sie gebar und die, welche aus ihr entsteht" (11[202]); "der, der ihn gebar" (11[245]) | The one that gave birth to it and the one that arises from it; the one that gave birth to it | Formal assumption, with textual motivation: necessary succession is a direct textual statement; excluding every law that depends on time is an open problem |
| Not yet at rest | `StillMoving` | "Der augenblickliche Zustand widerspricht der Annahme" (11[245]) | The present state contradicts the assumption (that an equilibrium was ever reached) | Textual inference: it reads his equilibrium as rest, the narrow reading (see Equilibrium) |

The autonomous law is the one premise Nietzsche uses without stating. His step from the return of the present state to the return of "the one that gave birth to it" and "the one that arises from it" needs each state to fix its successor, the same way whenever it occurs.

### Premise 5: three claims, three statuses

| Claim | Status |
|---|---|
| Nietzsche describes necessary succession between moments: "dem Augenblick, der diesen gebar … das Kind des jetzigen" (11[148]); "die, welche sie gebar und die, welche aus ihr entsteht" (11[202]); "Es giebt nur Nothwendigkeiten" (FW §109) | Direct textual statement |
| The argument assumes an autonomous, time-homogeneous law (`AutonomousLaw`) | Formal assumption, with the passages above as motivation |
| Nietzsche meant to exclude every law that depends on time | Open problem: "die Zeit, in der das All seine Kraft übt" (11[202]) leaves room for absolute time as a parameter of the law, without time being a further force |

Determinism in the broad sense, a law allowed to depend on the moment, constrains no single history: every history has one (`every_history_has_time_dependent_law`). All of the premise's content is autonomy. Without it, a world with three states, a fixed force and all of time, changing at every step, need not recur (`needs_autonomy`). Three states are the fewest: with two, change at every step forces a period of two (`two_states_never_at_rest_period_two`).

### State identity and the clock problem

What counts as the complete state decides both autonomy and finitude.

- *An unbounded clock in the state.* Recording the moment, `(t, w t)`, makes the law autonomous, but every augmented state is new, so nothing recurs, whatever the forces do (`autonomy_by_clock_has_infinitely_many_states`).
- *Time left out.* Autonomy is then a substantive assumption about the forces.
- *A periodic clock.* If the law depends on time only through `t mod N`, the augmented state `(t mod N, w t)` is finite and autonomous, and a great year follows (`great_year_of_periodic_time_dependence`).

So the clock theorem does not show that laws depending on time need infinitely many states. It shows that an *unbounded* clock in the state does. For this construction, putting the clock into the state, the boundary is between a clock that cycles and one that does not. It is not a boundary for every law that depends on time: a law that is not periodic in time may still be compatible with a great year, by another finite encoding or because the history never reaches the states on which it varies.

### Possible, admissible and actual states

| Kind of state | Finite? | What it does |
|---|---|---|
| Possible: all of `S` | not assumed | nothing |
| Admissible at the world's force (`Admissible`, premise 2) | formal assumption | sufficient for the conclusion with the other premises; not necessary (`recurrence_without_finite_arrangements`) |
| Actual (`Actual`) | derived (`actual_subset_admissible`) | necessary and sufficient for a great year, under the hypotheses of `great_year_iff_finite_states`: an autonomous law and an infinite past |

Conservation does not imply finitely many admissible states (`needs_finite_arrangements`), and infinitely many admissible states do not imply non-recurrence (`recurrence_without_finite_arrangements`). The second has a physical instance: a mass on a spring conserves its energy, has infinitely many states of each energy, and still returns exactly (`Oscillator.lean`, a comparison, not part of the notebook argument).

## The conclusion

| Part | Lean | Nietzsche | Translation | Status |
|---|---|---|---|---|
| A great year | `GreatYear` | "Alles ist unzählige Male dagewesen, insofern die Gesammtlage aller Kräfte immer wiederkehrt" (11[202]); "ein grosses Jahr des Werdens" (*Zarathustra* III) | Everything has been here countless times, insofar as the total arrangement of all forces always returns; a great year of becoming | Statement: direct textual statement. That it follows from the six premises: proved consequence (`nietzsche_argument`) |
| Returns forever | `ReturnsForever`, `returns_backward_forever` | "ein zweites drittes Mal … unzählige Male, vorwärts — und rückwärts" (11[245]) | A second, a third time … countless times, forwards and backwards | Statement: direct textual statement. That it follows from the six premises: proved consequence (`nietzsche_argument`) |
| Never at rest | `NeverAtRest` | "Wäre der Stillstand möglich, so wäre er eingetreten!" (11[190]); "Wäre ein Gleichgewicht der Kraft irgendwann einmal erreicht worden, so dauerte es noch" (11[245]) | If standstill were possible, it would have occurred! Had an equilibrium of force ever been reached, it would still last | Statement: direct textual statement. That it follows from the six premises: proved consequence (`nietzsche_argument`) |

All three follow from the six premises (`nietzsche_argument`). The six premises can all hold together, so this is not vacuous (`premises_consistent`). Each premise is needed for some part (`needs_fixed_force`, `needs_finite_arrangements` and the rest). The great year and the restlessness need only the infinite past, not the infinite future (`great_year_without_infinite_future`, `never_at_rest_without_infinite_future`). That is the shape of his own reasoning in 11[245] and 36[15], which runs backwards from the present.

**Given an infinite past and an autonomous law, the great year is exactly a finite world.** In 11[245] Nietzsche describes the recurrence as all becoming moving "in der Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände" (in the repetition of a determinate number of perfectly identical states): recurrence and a finite number of states in one breath. Given an infinite past and a law, the two are the same thing: the great year holds if and only if the world only ever takes finitely many states (`great_year_iff_finite_states`). Neither hypothesis can be dropped (`finite_states_need_law`, `finite_states_need_infinite_past`), and both sides can be true or false (`great_year_iff_finite_states_nonvacuous`). *Proved.*

## The modelling choices

A formal model has to fix some things the notes leave open. Each choice below is a *formal assumption*, motivated by his words as described.

1. **A state is a total arrangement.** The model's state is the whole world at one moment: his "Gesammtlage aller Kräfte" (11[202]). He says the recurrence holds only for that: whether anything less than the total arrangement has ever been here before "ist ganz unerweislich" (is quite unprovable).
2. **Moments count successive arrangements, not seconds.** In 11[245] "alles Werden" (all becoming) moves "in der Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände" (in the repetition of a determinate number of perfectly identical states). That a history keeping a force with finitely many admissible arrangements cannot change continuously is *proved* (`finite_admissible_world_cannot_flow`), given that distinct arrangements are separated in a topology on the states. The separation is a *formal assumption*, motivated by 11[202], "zwei verschiedene Gesammtlagen [können] nichts Gleiches haben" (two different total arrangements can have nothing the same), which speaks of what arrangements share, not of nearness. That the world moves in ticks is also a *formal assumption* (see Clock time). Clock time is added in `ContinuousTime.lean`.
3. **Force is one quantity per state.** He does not say what kind of quantity force is. The model uses only that each state has an amount and that the world's amount is fixed.
4. **The law is necessity, not a law of nature.** *The Gay Science* §109: "Hüten wir uns, zu sagen, dass es Gesetze in der Natur gebe. Es giebt nur Nothwendigkeiten" (let us beware of saying that there are laws in nature; there are only necessities). The rule `f` says only that the present state necessarily fixes the next one.

## Clock time

If time is something the world exists in, "die Zeit, in der das All seine Kraft übt" (11[202]), the formal argument can be read in clock time (`ContinuousTime.lean`).

A history that keeps a force with finitely many admissible arrangements cannot change continuously, if distinct arrangements are separated in a topology on the states (`finite_admissible_world_cannot_flow`). The separation is a *formal assumption*: Nietzsche says nothing about which arrangements are near which, and without it even finitely many states can flow (`finite_world_can_flow_without_separation`). 11[202]'s "zwei verschiedene Gesammtlagen [können] nichts Gleiches haben" motivates it, but speaks of what arrangements share, not of nearness. Premise 2 makes only one level of the force finite, not the whole state space, which may be infinite and allow flow at another level (`finite_level_in_flowing_space`). The admissible arrangements do not force the world to move in ticks. The tick model adds three assumptions of its own: change happens by jumps; each arrangement lasts a finite, positive time; and those times have a positive lower bound. With finitely many arrangements, the third follows if each arrangement fixes its own duration.

| Way the world could move | Status |
|---|---|
| Continuous trajectories | Ruled out for a history that keeps a force with finitely many admissible arrangements, if arrangements are separated: *proved* (`finite_admissible_world_cannot_flow`); the separation is a *formal assumption* (`finite_world_can_flow_without_separation`) |
| Jumps between arrangements | *Formal assumption* |
| Discrete time | *Formal assumption* (`Argument.lean`) |
| Piecewise-constant histories in clock time | *Formal assumption* (`ClockHistory`) |
| An arrangement lasting for ever | Excluded only by assumption: each duration is a finite number (`infinite_time_one_transition`) |
| Transitions accumulating in finite time | Excluded only by a positive lower bound on durations (`no_zeno`, `zeno_without_lower_bound`) |

The duration stays explicit: `clock_recurrence_of_lawful_tempo` takes `D : S → ℝ`, a positive duration for each arrangement. With finitely many actual states, the shortest of them is a positive lower bound. If the duration depends on the occurrence, on absolute time or on outside conditions, finitude gives no lower bound.

- **Infinite time, infinitely many states.** Nietzsche's inference runs from infinite time to infinitely many states: "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen, d.h. alle möglichen Entwicklungen müssen schon dagewesen sein" (11[202]). That needs every arrangement to end. The model assumes it, reading his "never at rest" in clock time: in 36[15] the world never has the capacity for "being" for even "Einen Augenblick". *Textual inference.* Without it, infinite time can hold a single transition (`infinite_time_one_transition`); that is not a failure of the infinite past. The converse, that infinitely many arrangements take infinite time, is *proved* given a positive lower bound on durations (`no_zeno`), and fails without one (`zeno_without_lower_bound`).
- **A premise he needs for clock recurrence.** Exact recurrence in clock time needs the durations to repeat with the arrangements (`clock_period_of_repeating_durations`); without it the clock need not recur (`clock_needs_repeating_durations`). Nietzsche does not state this premise. It holds if "vollkommen gleiche" states, being perfectly identical, also last equally long (`clock_recurrence_of_lawful_tempo`). *Textual inference* as a reading; its consequences are *proved consequences*.
- **The return of the same.** The return that holds whatever the durations is a return of kind: the same arrangement after the same number of steps. Nietzsche's name for the doctrine, "Die Wiederkunft des Gleichen" (11[141]), the return of the same, speaks of exactly this. The distinction is MARKUS-LEARNING's. The thought that duration may be relative is the project's, not Nietzsche's.

## Where his inferences fail

Both failures are *proved*: each comes with a world in which his premises hold and the inferred claim fails.

1. **From fixed force to finitely many arrangements.** In 11[202] the second follows from the first with a "Folglich" (consequently). It does not follow: a fixed quantity can be arranged in infinitely many ways, and then nothing need return (`needs_finite_arrangements`). The premise is needed for his deduction, not for recurrence as such: with infinitely many possible arrangements a world can still recur exactly (`recurrence_without_finite_arrangements`), as a harmonic oscillator does. What recurrence needs, given a law and an infinite past, is finitely many actual states (`great_year_iff_finite_states`). This is where Georg Simmel's objection lands. The project keeps it as a premise of its own, stated as strongly as his words and no more.
2. **From the actual to the possible.** 11[202] says "alle möglichen Entwicklungen müssen schon dagewesen sein" (all possible developments must already have been here), and 14[188] says every possible combination is reached infinitely often. The six premises do not give this (`possible_states_need_not_occur`). A premise that does give it is so strong that it makes four of the six unnecessary (`every_possible_state_recurs`).

## The notes against each other

The 1881 notes are not of one mind about the possible and the actual. 11[245] claims less than 11[202]: "alle wirklichen Zustände müßten schon ihres Gleichen gehabt haben" (all actual states must already have had their like). It adds that equilibrium is a thinkable case that has not occurred, "folglich ist die Zahl der Möglichkeiten größer als die der Wirklichkeiten" (consequently the number of possibilities is greater than that of actualities). That is exactly what the six premises prove. Where the formal argument fails, then, Nietzsche had already drawn back himself, in the same notebook.

11[245] also ends with an argument from chance: given an enormous mass of cases, "ist die zufällige Erreichung des gleichen Wurfs wahrscheinlicher als die absolute Nie-Gleichheit" (the chance attainment of the same throw is more probable than absolute never-sameness). 14[188] speaks of the "großen Würfelspiel" (great dice game) of the world's existence. The modern form of that thought is Tier 4: a finite world run by fixed odds, in which every state can reach every other, returns to every state infinitely often with probability 1 (`markov_recurrence`).

## The physics he was answering

The fixed quantity of force is the first law of thermodynamics. Rudolf Clausius (1865) put the two laws together: the energy of the world is constant; the entropy of the world tends to a maximum. The second predicts a final equilibrium, the heat death of the universe. 14[188] answers it by name: if mechanism cannot escape the final state ("Finalzustand") that "Thompson" (William Thomson, Lord Kelvin) drew from it, then mechanism is refuted; and if the world could reach an equilibrium, "so müßte dieser Zustand erreicht sein. Aber er ist nicht erreicht" (this state would have to have been reached; but it has not been reached).

Whether Nietzsche's argument answers Thomson depends on what his "Gleichgewicht" means, and the project does not settle that by definition (`Equilibrium.lean`). Three concepts are kept apart: a mechanical standstill (the complete arrangement stops changing), a constant macrostate (a coarse description of the whole stops changing while the parts move), and a permanent condition of the arrangement, which covers both. The 1881 notes tie equilibrium to rest and standstill (11[148], 11[190], *direct*); 11[150] denies that the dead is the motionless (*inference*); 14[188] widens the target to any state with "die Dauer, die Unveränderlichkeit, das Ein-für-alle-Mal" (*inference*). Whether the target includes a constant macrostate is *contested*.

Heat death is a *motivating example* here and an *open problem*, not something modelled. Uniform temperature alone is not thermodynamic equilibrium; a model would need the relevant gradients and the impossibility of extracting work. Nothing here models that.

What is *proved* holds on every reading. `NeverAtRest` alone cannot tell a constant macrostate from a standstill (`never_at_rest_compatible_with_constant_macrostate`). Under the first five premises, any condition of the complete arrangement that fails now is never established for good (`no_permanent_condition_from_present_absence`), through the great year (`great_year_of_first_five`, `state_condition_always_of_permanent`). The present-state premise is 11[245]'s "Der augenblickliche Zustand widerspricht der Annahme", read at the level of whichever condition is meant: *textual inference*. It is not a claim that heat death is physically impossible.

Each premise of that theorem is needed:

| Premise removed | Countermodel | What fails | Physically meaningful? |
|---|---|---|---|
| Fixed force | `permanent_condition_without_fixed_force` | each state carries its own amount of force, so premise 2 holds with one arrangement per amount; the condition holds for good | No: merely consistent. Premise 2 works only with premise 1 |
| Finitely many arrangements | `permanent_condition_without_finite_arrangements` | a restless world with infinitely many states reaches a condition for good | The logical shape of a run-down: illustrative, not a thermodynamic model |
| Infinite past | `permanent_condition_without_infinite_past` | a world with a beginning reaches a condition once for all | Illustrative: a world with a beginning that settles; not a model of the second law |
| Infinite future | `permanent_condition_without_infinite_future` | time ends where the condition holds | No: "permanent" is trivial at a last moment |
| An autonomous law | `permanent_condition_without_autonomous_law` | the world changes once and for all | Yes, if becoming has no necessity, against FW §109 |
| The condition fails now | `never_at_rest_compatible_with_constant_macrostate` | the macrostate is constant throughout, yet the world is never at rest | Illustrative only: parts changing under a fixed coarse description; not a model of temperature |

## Rival readings

Interpreters disagree about what the recurrence is.

- **Cosmological readings** take the notebook argument as a claim about the world and assess it as one. Arthur Danto (1965) reconstructs it this way; Joe Krueger (1978) treats it as a cosmological hypothesis; Paul Loeb (2010) defends a cosmological reading of *Zarathustra*.
- **A divided doctrine.** Karl Löwith (1935) reads the recurrence as joining a cosmological doctrine and an ethical one that cannot be reconciled.
- **Practical readings** put the weight on *The Gay Science* §341, where the thought is a hypothesis ("What if a demon…"), and read the recurrence as a test or ideal of affirming one's life. Bernd Magnus (1978) reads it as an existential imperative; Alexander Nehamas (1985) as a claim about the self; Maudemarie Clark (1990) argues that Nietzsche did not accept the cosmology and reads the recurrence as an ideal of affirmation. Ivan Soll (1973) asks whether, with nothing carried over from one cycle to the next, the return of one's life should matter to one at all.
- **The objection.** Georg Simmel (1907) argued that the cosmology fails, with his wheels whose speeds have an irrational ratio.
- Neil Sinhababu (2024) surveys the debate.
- **The rival picture.** Augustine (*The City of God* XII.13) rejects cycles altogether, for a history with a beginning and events that happen once. [`OnceForAll.md`](OnceForAll.md) sets it beside the theorems here.

**Where this project stands.** It takes no side on what Nietzsche finally held. It reconstructs the argument he wrote in his notebooks, which is a cosmological argument on any reading, and it leaves the question of §341 alone. Its results bear on the debate all the same. A cosmological reading needs the argument to work, and the results say exactly how far it does: the recurrence of every actual state follows from premises he stated, the step to finitely many arrangements does not, and the recurrence of every possible state does not either. And by `great_year_iff_finite_states` the cosmological dispute reduces to a single question: whether the world only ever takes finitely many states. Given an eternal past and necessity, everything else is settled.

## References

- Friedrich Nietzsche, *Sämtliche Werke: Kritische Studienausgabe*, ed. Giorgio Colli and Mazzino Montinari (Berlin: de Gruyter, 1980), vols. 3, 4, 9, 11 and 13. Digital critical edition: [eKGWB on Nietzsche Source](http://www.nietzschesource.org/).
- Rudolf Clausius, "Über verschiedene für die Anwendung bequeme Formen der Hauptgleichungen der mechanischen Wärmetheorie", *Annalen der Physik und Chemie* 125 (1865), 353–400.
- William Thomson, "On a Universal Tendency in Nature to the Dissipation of Mechanical Energy", *Philosophical Magazine* 4 (1852), 304–306.
- Georg Simmel, *Schopenhauer und Nietzsche: Ein Vortragszyklus* (Leipzig: Duncker & Humblot, 1907), lecture VIII.
- Karl Löwith, *Nietzsches Philosophie der ewigen Wiederkehr des Gleichen* (1935); tr. J. Harvey Lomax, *Nietzsche's Philosophy of the Eternal Recurrence of the Same* (Berkeley: University of California Press, 1997).
- Arthur C. Danto, *Nietzsche as Philosopher* (New York: Macmillan, 1965).
- Ivan Soll, "Reflections on Recurrence: A Re-examination of Nietzsche's Doctrine, *die Ewige Wiederkehr des Gleichen*", in Robert C. Solomon (ed.), *Nietzsche: A Collection of Critical Essays* (Garden City, NY: Anchor Press, 1973).
- Bernd Magnus, *Nietzsche's Existential Imperative* (Bloomington: Indiana University Press, 1978).
- Joe Krueger, "Nietzschean Recurrence as a Cosmological Hypothesis", *Journal of the History of Philosophy* 16 (1978), 435–444.
- Alexander Nehamas, *Nietzsche: Life as Literature* (Cambridge, MA: Harvard University Press, 1985).
- Maudemarie Clark, *Nietzsche on Truth and Philosophy* (Cambridge: Cambridge University Press, 1990).
- Paul S. Loeb, *The Death of Nietzsche's Zarathustra* (Cambridge: Cambridge University Press, 2010).
- Neil Sinhababu, [*Nietzsche on the Eternal Recurrence*](https://doi.org/10.1017/9781009443180) (Cambridge Elements, 2024).
