# Quantum recurrence

An informal companion to [`EternalRecurrence/Tier5.lean`](../EternalRecurrence/Tier5.lean).

## What a quantum state is

A classical wheel has a position. A quantum system has a **state vector** `ψ`: a list of complex numbers, one for each distinguishable outcome. The squared length of each number is the probability of that outcome, so the whole vector has length 1.

Energy is described by an operator `H`, the **Hamiltonian** (after William Rowan Hamilton). Its special values `E₁, E₂, …` are the **energy levels** the system can have. *Quantum* is Latin for "how much": in a confined system, energy comes in separate amounts.

## Why time is a set of wheels

Write the state as a sum over energy levels. Over a time `t`, the part with energy `E` is multiplied by `exp(-iEt)` (in units where `ħ = 1`). That factor is a point on a circle, turning at a speed set by `E`.

So a system with `n` energy levels is `n` wheels, each with its own speed. This is Simmel's machine again. (Physically one wheel is redundant: turning every wheel by the same amount, a *global phase*, changes no prediction, so only the `n − 1` differences between wheels matter. The Lean theorem measures the vector itself, global phase included, so it uses all `n`.) If the speeds have irrational ratios, the wheels never realign exactly. By the same reasoning as in Tier 3, they realign as nearly as you like, infinitely often.

## The theorem

P. Bocchieri and A. Loinger, "Quantum Recurrence Theorem", *Physical Review* 107, 337–338 (1957), [doi:10.1103/PhysRev.107.337](https://doi.org/10.1103/PhysRev.107.337):

> If a system has discrete energy levels, then for every tolerance `ε > 0` its state returns to within `ε` of where it started.

(That is a paraphrase, not a quotation.)

## What is proved here, and what is not

| | Status |
|---|---|
| Finite-dimensional state space, hence finitely many energy levels | **Proved**: `quantum_recurrence` |
| Infinitely many discrete levels | Not formalized |
| Continuous spectrum, such as a free particle | The theorem does not apply. A wave packet can spread out and never return. |

Whether any of this applies to our universe is an open question in cosmology. With a positive cosmological constant, L. Dyson, M. Kleban and L. Susskind argue, under contested assumptions about horizons, that the universe behaves like a finite system that recurs, and they draw severe paradoxes from that conclusion ("Disturbing Implications of a Cosmological Constant", *JHEP* 0210 (2002) 011, [arXiv:hep-th/0208013](https://arxiv.org/abs/hep-th/0208013)).

The step from finitely to infinitely many levels is short on paper. The probabilities add up to 1, so all but finitely many levels carry less than any given amount. Ignore those, and apply the finite case to the rest. In Lean it needs an energy operator on an infinite-dimensional space, which is usually unbounded, so it was left out.

The Lean proof takes a shortcut. The evolution operators of a finite-dimensional system are *unitary* (they preserve length), and the unitary operators form a *compact* space (closed and bounded). In a compact group the powers of any element come back near the identity infinitely often, which Mathlib already knows.

## How long would it take?

The theorem gives no time limit, but an older one does. Dirichlet's simultaneous approximation theorem says that for any `n` wheels and any whole number `M ≥ 1`, some tick `q` with `1 ≤ q ≤ Mⁿ` puts every wheel within `1/M` of a turn of its mark. It is a pigeonhole argument, like Tier 0's. A wheel that is off by a fraction `x` of a turn moves its part of the state by at most `2πx`, and the probabilities add up to 1, so the whole state is then within `2π/M` of where it began. Taking `M` about `2π/ε`, a return to within `ε` is guaranteed within about `(2π/ε)ⁿ` ticks. That is an upper bound, not a prediction. For everyday objects `n` is astronomically large, so the return is certain in the mathematics and far beyond observation. (Dirichlet's theorem is formalized as `dirichlet` in [`Tier6.lean`](../EternalRecurrence/Tier6.lean). The step from it to the bound `(2π/ε)ⁿ` for quantum states is not: `quantum_great_year` gives a period without a number.)
