# Changelog

## Unreleased

Every claim in the documentation now matches what is proved.

- **Argument.** Premise 1 is now a *fixed* quantity of force, as in fragment 11[202], instead of a bounded one. The conclusion is split into three parts (great year, returns forever, never at rest), and each dropped-premise theorem states which parts survive. New: Nietzsche's stronger claim that every possible state occurs, shown not to follow from the six premises, and shown to follow from a seventh.
- **Tier 1.** `eternal_recurrence_fintype` now gives the true tail length: moments in the tail never return. `exists_first_repeat` is renamed `exists_repeat`, since it need not find the first repeat.
- **Tier 2.** New `wheels_never_repeat`: no configuration occurs twice, not just the starting one.
- **Tier 3.** New `poincare_recurrence_nhds`, the "arbitrarily close to itself" form that the module description promised.
- **Tier 4.** The docstring no longer claims that random histories are aperiodic. New `swap_chain_periodic`: an irreducible chain that is exactly periodic.
- **Tier 5 and the quantum note.** The proof's route through compactness is described as it is. The return-time estimate is now Dirichlet's approximation theorem, stated as an upper bound.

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
