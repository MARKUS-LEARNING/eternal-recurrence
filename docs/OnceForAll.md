# Once for all: Augustine against the cycles

An informal companion to [`Premises.md`](Premises.md). It sets a classic rival of eternal recurrence, Augustine's, beside the theorems here, and asks at which premise the two part.

<img src="images/creation-first-day-1493.jpg" width="300" alt="Woodcut: two concentric circles, empty, inside a square; in the upper left corner a hand comes out of a cloud, two fingers raised.">

*The first day of creation, from Hartmann Schedel's Nuremberg Chronicle (1493), folio II verso. A circle, but not a cycle: it stands at a first moment.*

## From first principles

"It happened once" and "it happens again and again" are claims about the shape of time. Take a world with finitely many states and one fixed rule. Followed from a start, its history is a *tail* of moments that never return, then a *loop* (`eternal_recurrence_fintype`). So in such a world:

- What happens **once** lies on the tail.
- What **returns** lies on the loop.
- What holds **for good**, with nothing changing, is a loop of length 1.

A tail needs a first moment to start from. Take the first moment away, and the tail goes with it: with an infinite past every moment lies on the loop (`great_year_without_infinite_future`).

![Left: a first moment, state 0, passes once to state 1, which holds for good. Right: four states in a closed loop, with no first moment.](images/line-and-loop.svg)

## What Augustine says

In *The City of God* XII.13 (chapter 14 in the Latin numbering), finished in the 420s, Augustine answers "some philosophers" (*quidam philosophi*) who bring in cycles of time, *circuitus temporum*. He names none of them. The view that he describes, in which the same people return, resembles one reported of the Stoics.

- **The cycles.** On their view "this same Plato and the same school, and the same disciples" (*idem Plato et … eadem schola idemque discipuli*) have been repeated and will be repeated, through countless ages.
- **The answer.** "For once Christ died for our sins; and, rising from the dead, He dieth no more" (*semel enim Christus mortuus est pro peccatis nostris*). The word that does the work is *semel*, "once".
- **The beginning.** In XI.6 the world was made "not in time, but simultaneously with time" (*non est mundus factus in tempore, sed cum tempore*). So there is no earlier moment, not even an empty one.
- **The end.** In XII.20 he argues that happiness which must be lost again is not true happiness. The final state has to last.

The mosaic ceiling of the Florence Baptistery (13th to early 14th century) puts both ends of this history in one dome, from the Genesis stories to the Last Judgment: [photograph by MatthiasKabel](https://commons.wikimedia.org/wiki/File:Florence_baptistery_ceiling_mosaic_7247px.jpg), Wikimedia Commons, [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0). The rings are again circles in space, not cycles in time.

These are arguments from faith and about happiness. They are not a refutation of the notebook argument, which came more than fourteen centuries later.

## The world in Lean

`permanent_condition_without_infinite_past` in [`Equilibrium.lean`](../EternalRecurrence/Equilibrium.lean) has the same outline. Time starts at `0`. A condition fails at `0`, and from `1` on it holds for good.

| Premise | In that world | In Augustine's picture |
|---|---|---|
| Fixed force | holds | not at issue |
| Finitely many arrangements | holds | not at issue |
| **Infinite past** | **fails: `0` is the first moment** | **denied: time begins with the world** |
| Infinite future | holds | affirmed: the final state has no end |
| Autonomous law | holds | doubtful: a God who acts freely is not one fixed rule |
| Not yet at rest | holds: state `0` passes to state `1` | affirmed: history is still under way |

**What this shows.** Denying the infinite past is *enough*. Keep Nietzsche's five other premises, and an event can still happen once and a condition can still be reached for good. In the other direction, with the first five premises in place, a condition that fails now is never established for good (`no_permanent_condition_from_present_absence`).

**What it does not show.**

- That this is Augustine's only disagreement with Nietzsche. He would probably refuse the autonomous law as well, and dropping that alone is also enough (`permanent_condition_without_autonomous_law`).
- That the two-state world is a model of creation or salvation. It shares their outline and nothing else.
- That time did or did not begin. Lean checks what follows from a premise, not whether the premise is true.

## Two words for once

In note 14[188] (1888) Nietzsche rules out any goal of the world that would contain "das Ein-für-alle-Mal", the once-for-all. Augustine's *semel* asserts just such a thing. The two words meet at the same point from opposite sides.

This comparison is the project's own. It is not evidence that Nietzsche had Augustine in mind there: the note names Dühring and Thomson. It does meet the idea of a beginning head on: the hypothesis of a created world, he says there, need not trouble us, because "create" is only a word left over from ages of superstition (paraphrased from the English of *The Will to Power* §1066). That sets the hypothesis aside without refuting it, so the infinite past stays a premise.

## The words

| Word | Root sense |
|---|---|
| *Circuitus* | Latin *circum*, "around", and *ire*, "to go": a going round. English *circuit*. |
| *Semel* | Latin, "once, a single time". |
| دور *dawr* | Arabic, "turn, cycle", from the root د-و-ر *d-w-r*, "to turn". From the same root come دائرة *dāʾira*, "circle", and مدار *madār*, "orbit". |
| مرة *marra* | Arabic, "one time", from the root م-ر-ر *m-r-r*, "to pass by". What happens once passes; what recurs turns. |

## Sources

- Augustine, *De civitate Dei* XI.6, XII.13 and XII.20, tr. Marcus Dods (1871). English: [XI.6](https://www.logoslibrary.org/augustine/city/1106.html), [XII.13](https://logoslibrary.org/augustine/city/1213.html). Latin beside English: [XI.6](https://bkv.unifr.ch/works/cpl-313/compare/de-civitate-dei-ccsl/307/the-city-of-god), [XII.13](https://bkv.unifr.ch/works/cpl-313/compare/the-city-of-god/350/de-civitate-dei-ccsl), [XII.20](https://bkv.unifr.ch/works/cpl-313/versions/the-city-of-god/divisions/357). Chapter numbers are those of the English translation.
- Nietzsche, note 14[188]: see [`TextualFoundations.md`](TextualFoundations.md), section 2.
- Hartmann Schedel, *Liber chronicarum* (Nuremberg: Anton Koberger, 1493), folio II verso. The woodcut is in the public domain by age; it is cropped here from a later reproduction printed in blue.
