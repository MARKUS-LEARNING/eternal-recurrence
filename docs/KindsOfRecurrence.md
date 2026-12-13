# Kinds of recurrence

An informal companion to the results table in the [README](../README.md).

"The world returns" can mean several different things, and the theorems in this project prove different ones. This note separates them. Moving from one sense to another without noticing is the easiest way for an argument about recurrence to go wrong, and Simmel's objection to Nietzsche is an example: it shows that "finitely many states return exactly" does not carry over to wheels, which return only approximately.

## The senses proved here

| Sense | What it says | Proved by |
|---|---|---|
| **Ends in a loop** | After some first stretch, the history repeats with a fixed period. | `eternal_recurrence`, `eternal_recurrence_fintype` (Tiers 0 and 1) |
| **The start returns** | The starting state itself occurs again. | `this_very_moment_returns`, `every_state_returns_iff_bijective` (Tier 1) |
| **A great year** | One period brings every moment back, with no first stretch left over. If time stops, the last moments repeat earlier ones instead of later ones. | `nietzsche_argument`, `great_year_without_infinite_future`, `great_year_iff_finite_states`, `returns_backward_forever` (Argument) |
| **Close return, from every start** | For any tolerance, the state comes back that close to where it started, infinitely often, whatever the start. | `wheels_return_approximately` (Tier 3), `quantum_recurrence` (Tier 5) |
| **Close return, from almost every start** | The same, except for a set of starts of total size zero. | `poincare_recurrence_nhds` (Tier 3) |
| **Return to a region, from almost every start** | A state in a region comes back to that region infinitely often, except for a set of starts of total size zero. | `poincare_recurrence` (Tier 3) |
| **Return with probability 1** | In a random process, each state is visited infinitely often, except on runs of total probability zero. | `markov_recurrence` (Tier 4) |

## Which senses imply which

These implications hold, and each is immediate from the definitions:

- Given an infinite future, a great year implies that every state returns, which implies that the history ends in a loop.
- Exact return implies close return, for every tolerance.
- Close return from every start implies close return from almost every start.

These do **not** hold. Each comes with the counterexample that shows it:

| Does not follow | Counterexample |
|---|---|
| Ends in a loop ⇏ the start returns | `transient_never_returns`: a rule that cannot be run backwards loses its first state for good. |
| The start returns ⇏ every *possible* state occurs | `possible_states_need_not_occur`: a world that alternates between two of its three possible states. |
| Close return ⇏ exact return | `irrational_wheel_never_returns` with `irrational_wheel_dense`: the irrational wheel comes as close as you like to its start and never reaches it. `three_wheels_return_approximately` says the same of Simmel's machine. |
| Return with probability 1 ⇏ a loop, and the reverse | `swap_chain_periodic` is a random process that happens to be exactly periodic. A random process whose runs are not periodic is standard but not formalized here. |
| Almost every start ⇏ every start | Not formalized here. A standard example: states `0` and `1`, a rule sending both to `1`, and all the size on `1`. The rule preserves size, yet `0` never returns, because its region has size zero. |

## Where the gaps are bridged

Two results in this project move from a weaker sense to a stronger one, and in each case it takes an extra fact:

- **From almost every start to every start.** `wheels_return_approximately` starts from Poincaré's theorem, which allows exceptions. Rotating all the wheels by the same amount changes nothing about how they turn, so a start that returns can be shifted onto any other start. That removes the exceptions.
- **From a loop to a great year.** In Tier 1 a finite world may have a first stretch that never comes back. In `nietzsche_argument` the infinite past leaves no room for one, so every moment returns. The infinite future is not needed for this step: `great_year_without_infinite_future` gets the great year from the infinite past alone.

## Quantum states

`quantum_recurrence` measures the distance between state vectors. Physically, two vectors that differ only by a global phase are the same state. The distance between the physical states is at most the distance between the vectors, so a close return of the vector is also a close return of the physical state. This step is not formalized here.
