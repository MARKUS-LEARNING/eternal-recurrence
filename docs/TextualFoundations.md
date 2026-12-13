# Textual foundations

This note sets each premise and each part of the conclusion beside the passages it rests on: the German, a translation, the neighbouring fragments, what the passage supports, what it does not establish, the Lean definition, and the status of the link. [`Premises.md`](Premises.md) is the shorter ledger; [`ClaimRegister.md`](ClaimRegister.md) gives the status of every hypothesis of every headline theorem.

**Statuses.** The vocabulary of [`Premises.md`](Premises.md): *direct textual statement* (the passage says it), *textual inference* (a reasonable reading of the passage), *formal assumption* (the model needs it, whether or not Nietzsche states it), *proved consequence*, *physical correspondence*, *open problem*.

**Rules followed here.**

- The 1881 notebook argument (notebook 11, fragments 11[141] to 11[313]) comes first and stands on its own. The later notebooks, 36[15] (1885) and 14[188] (1888, the engagement with Thomson), have a section of their own.
- A later passage may be cited as *later evidence*. It never settles an ambiguity in an earlier one.
- Published works (*The Gay Science*, *Thus Spoke Zarathustra*) are a different kind of text from the notebooks, and are marked as such.
- The German follows the eKGWB, including Nietzsche's spelling. Translations are this project's own. Every German quotation in the repository is checked against the eKGWB (see the last section).

**Citations.** Notebook 11 (spring–autumn 1881) is in KSA 9, notebook 36 (June–July 1885) in KSA 11, and notebook 14 (spring 1888) in KSA 13; eKGWB identifiers are `NF-1881,11[n]`, `NF-1885,36[n]` and `NF-1888,14[n]`. *The Gay Science* is KSA 3 (`FW`); *Thus Spoke Zarathustra* is KSA 4 (`Za`).

## 1. The 1881 notebook argument

**The passages and their neighbours.** The argument is spread over a few fragments of notebook 11, among many on other subjects.

- **11[141]** is the plan headed "Die Wiederkunft des Gleichen. Entwurf." (The return of the same. Draft.), dated "Anfang August 1881 in Sils-Maria". It is about what the thought would mean for a life, not about why it is true. Its neighbours, 11[140] and 11[142], are on false opposites and on revelation.
- **11[148]** gives the argument in its first form, from the world of forces suffering "keine Verminderung" and "keinen Stillstand" to the return of "diesen Augenblick". It ends in the image of the hourglass. Its neighbours, 11[147] and 11[149], are on how a new teaching spreads and on chemical formulas.
- **11[150]**, two fragments later, denies that anything is motionless.
- **11[190]** is three sentences on equilibrium and standstill. Its neighbours, 11[189] and 11[191], are on the individual and on herd and shepherd.
- **11[202]** is the fullest derivation: determinate force, a determinate number of arrangements, infinite time, and so repetition. Its neighbours, 11[201] (against the universe as an organism) and 11[203] (on how the thought of repetition has worked so far), are not part of the derivation.
- **11[245]** argues from the present state against a past equilibrium, then to repetition forwards and backwards. It ends on possibility and chance. Its neighbours, 11[244] and 11[246], are on temperament and salts and on commercial culture.

### Premise 1: a fixed quantity of force (`FixedForce`)

- **Passage.** 11[202].
- **German.** "Das Maaß der All-Kraft ist bestimmt, nichts „Unendliches“: hüten wir uns vor solchen Ausschweifungen des Begriffs!" Later in the same fragment: "die Kraft ist ewig gleich und ewig thätig".
- **Translation.** The measure of the all-force is determinate, nothing "infinite": let us beware of such excesses of the concept! The force is eternally the same and eternally active.
- **Context.** The first premise of 11[202]. 11[148] begins in the same place: "Die Welt der Kräfte erleidet keine Verminderung" (the world of forces suffers no diminution).
- **Supports.** A total amount of force that is determinate, not infinite, and the same at every time.
- **Does not establish.** What kind of quantity force is, or that it is a real number. That it is the energy of the first law of thermodynamics: that link is this project's reading of the period, not his statement.
- **Lean.** `FixedForce T w force`: some `c` with `force (w t) = c` at every moment of `T`.
- **Status.** Direct textual statement.

### Premise 2: finitely many arrangements (`FiniteArrangements`, `Admissible`, `Actual`)

- **Passage.** 11[202]; also 11[245].
- **German.** "Folglich ist die Zahl der Lagen Veränderungen Combinationen und Entwicklungen dieser Kraft, zwar ungeheuer groß und praktisch „unermeßlich“, aber jedenfalls auch bestimmt und nicht unendlich." In 11[245], as a supposition with a question mark: "vorausgesetzt, daß die Zahl der Fälle nicht unendlich ist".
- **Translation.** Consequently the number of positions, changes, combinations and developments of this force is, though enormously large and practically "immeasurable", in any case also determinate and not infinite. "Provided that the number of cases is not infinite."
- **Context.** "Folglich": he derives it from premise 1.
- **Supports.** Finitely many arrangements of the world's force.
- **Does not establish.** That it follows from premise 1. It does not (`needs_finite_arrangements`), so here it is a premise of its own. Nor that every possible arrangement is actual. 11[245] separates them: "Der Stillstand der Kräfte, ihr Gleichgewicht ist ein denkbarer Fall: aber er ist nicht eingetreten, folglich ist die Zahl der Möglichkeiten größer als die der Wirklichkeiten" (the standstill of forces, their equilibrium, is a conceivable case: but it has not occurred, consequently the number of possibilities is greater than that of actualities).
- **Lean.** `FiniteArrangements T w force`: for each amount the world actually has, the arrangements `Admissible force c` holding that amount are finite. `Actual T w` is the set of states the world takes. The Lean premise is weaker than his words: it constrains only the amounts the world has.
- **Status.** Direct textual statement. His derivation of it from premise 1 is not valid.

### Premise 3: an infinite past (`InfinitePast`)

- **Passage.** 11[202]; 11[245].
- **German.** "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen" (11[202]). "denn bis jetzt ist schon eine Unendlichkeit verflossen"; "weil immer von jedem Augenblick rückwärts gerechnet schon eine Unendlichkeit verflossen ist" (11[245]).
- **Translation.** Up to this moment an infinity has already elapsed. For up to now an infinity has already passed; because, reckoning backwards from any moment, an infinity has always already passed.
- **Context.** In both fragments the infinite past carries the inference to repetition.
- **Supports.** Time without a beginning.
- **Does not establish.** That infinitely many *arrangements* have elapsed. That needs every arrangement to end (`infinite_time_one_transition`).
- **Lean.** `InfinitePast T`: every moment of `T` has a predecessor in `T`.
- **Status.** Direct textual statement.

### Premise 4: an infinite future (`InfiniteFuture`)

- **Passage.** 11[202]; 11[245].
- **German.** "Wohl aber ist die Zeit, in der das All seine Kraft übt, unendlich d.h. die Kraft ist ewig gleich und ewig thätig" (11[202]). "ebenso daß er ein zweites drittes Mal da sein wird — unzählige Male, vorwärts" (11[245]).
- **Translation.** But the time in which the universe exerts its force is infinite, that is, the force is eternally the same and eternally active. Likewise that it will be here a second, a third time, countless times, forwards.
- **Context.** 11[202] does not separate past from future; its next sentence is about the past.
- **Supports.** Time without an end, read from "unendlich", "ewig thätig" and "vorwärts".
- **Does not establish.** That the future is needed for the great year. It is not (`great_year_without_infinite_future`); it is needed only for the returns to go on.
- **Lean.** `InfiniteFuture T`: every moment of `T` has a successor in `T`.
- **Status.** Textual inference.

### Premise 5: an autonomous law (`AutonomousLaw`)

- **Passage.** 11[148]; 11[202]; 11[245].
- **German.** "und ebenso steht es mit dem Augenblick, der diesen gebar und mit dem, welcher das Kind des jetzigen ist" (11[148]). "Folglich muß die augenblickliche Entwicklung eine Wiederholung sein und so die, welche sie gebar und die, welche aus ihr entsteht" (11[202]). "Und wenn dieser augenblickliche Zustand da war, dann auch der, der ihn gebar und dessen Vorzustand zurück" (11[245]).
- **Translation.** And so it is with the moment that gave birth to this one and with the one that is the child of the present one. Consequently the present development must be a repetition, and so must the one that gave birth to it and the one that arises from it. And if this present state was here, then so was the one that gave birth to it, and its prior state, back.
- **Context.** Each time, the step comes right after the return of the present state.
- **Supports.** Necessary succession between moments: the present state is born of the one before and gives birth to the next.
- **Does not establish.** Three things.
  - That the law is *autonomous*, the same rule at every time. That is a formal assumption the step needs; these passages motivate it.
  - That he meant to exclude every law that depends on time. That is an open problem: "die Zeit, in der das All seine Kraft übt" leaves room for absolute time as a parameter of the law.
  - That a forward law alone brings back "the one that gave birth to it". The step backwards follows in the model from the great year, which uses the infinite past, not from the law.
- **Lean.** `AutonomousLaw T w`: one `f : S → S` with `w (t + 1) = f (w t)` throughout. Determinism with a time-dependent law (`TimeDependentLaw`) constrains no single history (`every_history_has_time_dependent_law`).
- **Status.** Necessary succession: direct textual statement. Autonomy: formal assumption, with textual motivation. Exclusion of time-dependent laws: open problem. Later evidence (14[188]) and a published passage (FW §109) are given in sections 2 and 3.

### Premise 6: not yet at rest (`StillMoving`)

- **Passage.** 11[245]; 11[148].
- **German.** "Wäre ein Gleichgewicht der Kraft irgendwann einmal erreicht worden, so dauerte es noch: also ist es nie eingetreten. Der augenblickliche Zustand widerspricht der Annahme." (11[245]). "Die Welt der Kräfte erleidet keinen Stillstand: denn sonst wäre er erreicht worden, und die Uhr des Daseins stünde still." (11[148]).
- **Translation.** Had an equilibrium of force ever been reached, it would still last: so it has never occurred. The present state contradicts the assumption. The world of forces suffers no standstill: for otherwise it would have been reached, and the clock of existence would stand still.
- **Context.** 11[245] opens with this, before the repetition argument.
- **Supports.** The present is not a state of equilibrium.
- **Does not establish.** What "Gleichgewicht" means: rest of the whole arrangement, or something coarser (see the equilibrium entries below). `StillMoving` takes the narrow reading, rest.
- **Lean.** `StillMoving T w`: at some moment the world changes from one step to the next.
- **Status.** Textual inference.

### The conclusion

The whole conclusion is `Recurrence`: a great year, returns forever, and never at rest, together.

#### A great year (`GreatYear`)

- **Passage.** 11[202]; 11[148]; 11[245].
- **German.** "Alles ist unzählige Male dagewesen, insofern die Gesammtlage aller Kräfte immer wiederkehrt." (11[202]). "So diesen Augenblick: er war schon einmal da und viele Male und wird ebenso wiederkehren, alle Kräfte genau so vertheilt, wie jetzt" (11[148]). "D.h. es bewegt sich alles Werden in der Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände." (11[245]).
- **Translation.** Everything has been here countless times, insofar as the total arrangement of all forces always returns. So this moment: it was here once already and many times, and will return likewise, all forces distributed exactly as now. That is, all becoming moves in the repetition of a determinate number of perfectly identical states.
- **Supports.** The return of the total arrangement, countless times. That it returns with one period, a cycle, is read from 11[245]'s "Wiederholung einer bestimmten Zahl".
- **Does not establish.** That anything less than the total arrangement returns: "Ob je, davon abgesehen, irgend etwas Gleiches dagewesen ist, ist ganz unerweislich" (whether, apart from that, anything the same has ever been here is entirely unprovable; 11[202]). The name "great year" is from *Zarathustra* (section 3).
- **Lean.** `GreatYear T w`: one `p > 0` with `w (t + p) = w t` throughout.
- **Status.** The return of the total arrangement: direct textual statement. The single period: textual inference. That it follows from the six premises: proved consequence (`nietzsche_argument`).

#### Returns forever (`ReturnsForever`)

- **Passage.** 11[245].
- **German.** "daß er auch ein zweites drittes usw. Mal schon da war — ebenso daß er ein zweites drittes Mal da sein wird — unzählige Male, vorwärts — und rückwärts."
- **Translation.** That it was already here a second, third time and so on; likewise that it will be here a second, third time; countless times, forwards and backwards.
- **Lean.** `ReturnsForever T w`; backwards, `returns_backward_forever`.
- **Status.** Direct textual statement. That it follows: proved consequence.

#### Never at rest (`NeverAtRest`)

- **Passage.** 11[148]; 11[190].
- **German.** "Die Welt der Kräfte kommt also nie in ein Gleichgewicht, sie hat nie einen Augenblick der Ruhe, ihre Kraft und ihre Bewegung sind gleich groß für jede Zeit." (11[148]). "Folglich auch kein Stillstand der Kraft überhaupt. Wäre der Stillstand möglich, so wäre er eingetreten!" (11[190]).
- **Translation.** The world of forces thus never comes into an equilibrium, it never has a moment of rest, its force and its motion are equally great for every time. Consequently no standstill of force at all. If standstill were possible, it would have occurred!
- **Supports.** Change at every moment.
- **Does not establish.** That no coarser condition of the whole is ever permanent (see below).
- **Lean.** `NeverAtRest T w`: the arrangement changes at every step.
- **Status.** Direct textual statement. That it follows: proved consequence.

### Possible and actual states (`EveryPossibleStateOccurs`, `LawConnectsAllStates`)

- **Passage.** 11[202]; 11[148]; against them, 11[245].
- **German.** "bis diesen Augenblick ist schon eine Unendlichkeit abgelaufen, d.h. alle möglichen Entwicklungen müssen schon dagewesen sein" (11[202]). "Welchen Zustand diese Welt auch nur erreichen kann, sie muß ihn erreicht haben und nicht einmal, sondern unzählige Male." (11[148]). Against: "folglich ist die Zahl der Möglichkeiten größer als die der Wirklichkeiten" (11[245]).
- **Translation.** Up to this moment an infinity has already elapsed, that is, all possible developments must already have been here. Whatever state this world can reach, it must have reached it, and not once but countless times. Against: consequently the number of possibilities is greater than that of actualities.
- **Supports.** In 11[202], that every possible development has occurred. 11[148] says less: every state the world *can reach*.
- **Does not establish.** That every possible state occurs follows from the six premises. It does not (`possible_states_need_not_occur`), and 11[245] denies it.
- **Lean.** `EveryPossibleStateOccurs`. `LawConnectsAllStates` is a premise that would give it (`every_possible_state_recurs`); no 1881 passage states it.
- **Status.** Contested within notebook 11: an open problem. `LawConnectsAllStates` is a formal assumption. For a later passage close to it, see 14[188] in section 2.

### Equilibrium (`StandstillFrom`, `MacroConstantFrom`, `PermanentFrom`)

- **Passage.** 11[148]; 11[190]; 11[245]; 11[150].
- **German.** "Ein labiles Gleichgewicht kommt in der Natur so wenig vor, wie zwei congruente Dreiecke." (11[190]). "Wir können uns das Werden nicht anders denken als den Übergang aus einem beharrenden todten Zustand in einen anderen beharrenden todten Zustand. Ach, wir nennen das „Todte“ das Bewegungslose! Als ob es etwas Bewegungsloses gäbe!" (11[150]).
- **Translation.** An unstable equilibrium occurs in nature as rarely as two congruent triangles. We cannot think of becoming otherwise than as the passage from one persisting dead state to another persisting dead state. Ah, we call the "dead" the motionless! As if there were anything motionless!
- **Supports.** In 1881, equilibrium tied to rest and standstill (11[148], 11[190]), and a denial that anything is motionless (11[150]).
- **Does not establish.** Whether his target includes a condition of the whole that holds while the parts move. That is contested, and is not settled by definition.
- **Lean.** `StandstillFrom` (the arrangement stops changing), `MacroConstantFrom` (a coarse description stops changing), `PermanentFrom` (a condition of the arrangement holds from some moment on, covering both).
- **Status.** The concepts are formal. Which one he targets is an open problem. For the 1888 widening of the target, see 14[188]. 11[245]'s "Der augenblickliche Zustand widerspricht der Annahme" is a direct textual statement about an equilibrium of force; using it for any condition of the complete arrangement (`no_permanent_condition_from_present_absence`) is a textual inference.

### Clock time (`ClockHistory`, `Covers`, `ClockPeriodic`)

- **Passage.** 11[202]: "die Zeit, in der das All seine Kraft übt" (the time in which the universe exerts its force). 11[245]: "es bewegt sich alles Werden in der Wiederholung einer bestimmten Zahl vollkommen gleicher Zustände".
- **Supports.** A time the world exists in; becoming as a succession of states.
- **Does not establish.** That the world moves in ticks: jumps, finite positive durations and a lower bound on them are formal assumptions (`ContinuousTime.lean`). That becoming is a succession of steps: 11[245] counts states and does not say how the world passes from one to the next, so that is a textual inference. Nor any topology on the states. 11[202]'s "zwei verschiedene Gesammtlagen [können] nichts Gleiches haben" (two different total arrangements can have nothing the same) speaks of what two arrangements share, not of which are near which.
- **Lean.** `finite_admissible_world_cannot_flow` rules out continuous change for a history that keeps a force with finitely many admissible arrangements, given that distinct arrangements are separated (a `T1Space`). Without the separation, finitely many states can flow (`finite_world_can_flow_without_separation`). Premise 2 does not make the whole state space finite (`finite_level_in_flowing_space`).
- **Status.** Formal assumptions, with textual motivation. The separation of arrangements is a formal assumption.

## 2. Later notebooks

These are *later evidence*. They show how he returned to the argument; they do not settle what the 1881 notes leave open.

### 36[15] (June–July 1885; KSA 11)

- **German.** "Hätte die Welt ein Ziel, so müßte es erreicht sein." "hätte sie nur Einen Augenblick in allem ihrem Werden diese Fähigkeit des Seins, so wäre es wiederum mit allem Werden längst zu Ende". "einer endlichen, bestimmten, unveränderlich gleich großen Kraft, wie es die Welt ist".
- **Translation.** If the world had a goal, it would have to have been reached. If it had, for even one moment in all its becoming, this capacity for being, then all becoming would long since have come to an end. A finite, determinate force, unchangeably equal in size, such as the world is.
- **Bears on.** Premise 1 (a fixed force), premise 6 and the final state, and every arrangement ending (see Clock time). Its neighbours, 36[14] on Wagner and 36[16] on European morality, are on other subjects.

### 14[188] (spring 1888; KSA 13, p. 374): the engagement with Thomson

- **German, section 3.** "Nichts kann mich hindern, von diesem Augenblick an rückwärts rechnend zu sagen ich werde nie dabei an ein Ende kommen", against Dühring, with "regressus in infinitum".
- **German, section 4.** "Wenn die Welt überhaupt erstarren, vertrocknen, absterben, Nichts werden könnte, oder wenn sie einen Gleichgewichtszustand erreichen könnte, oder wenn sie überhaupt irgend ein Ziel hätte, das die Dauer, die Unveränderlichkeit, das Ein-für-alle-Mal in sich schlösse … so müßte dieser Zustand erreicht sein. Aber er ist nicht erreicht". Then: "Kann z.B. der Mechanismus der Consequenz eines Finalzustandes nicht entgehen, welche Thompson ihm gezogen hat, so ist damit der Mechanismus widerlegt."
- **German, section 5.** "Wenn die Welt als bestimmte Größe von Kraft und als bestimmte Zahl von Kraftcentren gedacht werden darf … so folgt daraus, daß sie eine berechenbare Zahl von Combinationen, im großen Würfelspiel ihres Daseins, durchzumachen hat." "Und da zwischen jeder Combination und ihrer nächsten Wiederkehr alle überhaupt noch möglichen Combinationen abgelaufen sein müßten und jede dieser Combinationen die ganze Folge der Combinationen in derselben Reihe bedingt, so wäre damit ein Kreislauf von absolut identischen Reihen bewiesen".
- **Translation.**
  - *Section 3:* nothing can prevent me, reckoning backwards from this moment, from saying I shall never come to an end.
  - *Section 4:* if the world could stiffen, dry up, die off, become nothing, or reach a state of equilibrium, or had any goal at all that included duration, unchangeability, the once-for-all … this state would have to have been reached. But it has not been reached. If, for example, mechanism cannot escape the consequence of a final state that Thompson drew for it, then mechanism is refuted.
  - *Section 5:* if the world may be thought of as a determinate quantity of force and a determinate number of centres of force, it follows that it must go through a calculable number of combinations in the great dice game of its existence. And since between each combination and its next return all combinations still possible must have run through, and each of these combinations conditions the whole sequence of combinations in the same series, a cycle of absolutely identical series would be proved.
- **Bears on.**
  - The infinite past (section 3).
  - The final state, widened to "die Dauer, die Unveränderlichkeit, das Ein-für-alle-Mal" (section 4).
  - Premises 1 and 2 (section 5).
  - Autonomy: "jede dieser Combinationen die ganze Folge der Combinationen in derselben Reihe bedingt" states, in 1888, that each combination fixes the whole series.
  - A single cycle through all combinations, close to `LawConnectsAllStates`, which he presents as following ("müßten"), not as a premise.

  None of these settles the 1881 question it bears on.
- **Context.** 14[187] is on nothing being unchangeable in chemistry; 14[189] is on the philosopher as heir of the priest.

## 3. Published works

A published work is a different kind of text from a notebook: finished for readers, often in a voice not simply Nietzsche's own, and in *Zarathustra* a work of fiction.

- ***The Gay Science* §109** (1882; KSA 3). "Hüten wir uns, zu sagen, dass es Gesetze in der Natur gebe. Es giebt nur Nothwendigkeiten" (let us beware of saying that there are laws in nature; there are only necessities). It bears on premise 5: the rule `f` is necessity, not a law of nature.
- ***The Gay Science* §341** (1882; KSA 3). The published form of the thought, as a hypothesis put by a demon. It bears on the scope of this project: the notebooks argue for the recurrence, while §341 asks what believing it would mean.
- ***Thus Spoke Zarathustra* III, "Der Genesende"** (1884; KSA 4). His animals say to Zarathustra: "Du lehrst, dass es ein grosses Jahr des Werdens giebt" (you teach that there is a great year of becoming). The name `GreatYear` comes from here. The words are the animals', in a work of fiction.

## 4. Checking the quotations

`scripts/check_quotes.py` checks every German quotation in the repository against pages of the eKGWB saved from Nietzsche Source. It splits each quotation at ellipses and bracketed insertions, and looks for each piece in the cached text with whitespace collapsed and quotation marks removed. CI does not run it, because it needs the cached pages; run it with

```
python3 scripts/check_quotes.py <folder of saved eKGWB pages>
```

When this note was written, every German quotation in the repository matched, after two corrections. The repository had quoted 11[148] with *der Augenblick* where the text has *dem Augenblick*, in the dative. It had also quoted 11[245] with the word order changed; the text reads "es bewegt sich alles Werden in der Wiederholung". The titles of other authors' works in the bibliographies are not checked. KSA page numbers are not checked.
