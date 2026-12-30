# An existence criterion for order-invariant measures on sprinkled causal sets in flat expanding universes: Lean 4 proofs

This project proves in Lean 4 a large part of the main theorem, and one more theorem, of the article
B. Vignali, *An existence criterion for order-invariant measures on sprinkled causal sets in flat expanding universes* (2026), https://doi.org/10.5281/zenodo.25778280.

## The result in simple words

Take an expanding universe whose space is flat and infinite, and scatter events in it at random, in
proportion to the volume of spacetime. Light and matter allow some events to influence others: this gives a
partial order, "the cause comes before the effect". Can these events be born **one at a time**, in a random
list `x₀, x₁, x₂, …`, if no event may come before one of its causes and if no causal order is preferred? The
second condition means: given the set of the first `k` events, all their causal orders are equally likely.
The law of such a list is called an *order-invariant measure* (Brightwell and Łuczak). The list may leave some
events out forever.

It depends on how the universe expands. One number decides, the *birth blur*: there is a list if and only if it
is finite. The article proves this for every expansion that does not decrease at late times. The Lean proof covers four
cases, which contain the usual expansions, but not all of them.

## What is proved

The universe has the metric `-dt² + a(t)² |dx|²`, with `x` in `ℝ^d` and `d ≥ 1`. The function `a`
is positive and locally Lipschitz. The number `V(t)` is the volume before the time `t` per unit of comoving
space, `v = log V`, `ϱ = a^(d+1)` and `ℓ = V / ϱ`. The birth blur is the integral of `ℓ² dv` over `v ≥ 0`. In both theorems the
causal pasts have finite volume, and "almost surely" is meant for the random events.

| Lean theorem | Article | What is proved |
| --- | --- | --- |
| `UniverseBirth.existence_criterion` | Theorem A, first statement, in four cases | Let `V` tend to infinity and let `a` be nondecreasing at late times. Almost surely there is an order-invariant measure if and only if the birth blur is finite, and in that case there is one for which every event is born. This is proved in each of the four cases below. |
| `UniverseBirth.no_list_of_outgrowing_pasts` | Theorem 4.1, without the estimate (4.2) | Without a future horizon, if `V` is at arbitrarily late times arbitrarily small compared with the volume of the past of an event, then almost surely there is no order-invariant measure. Moreover, almost surely, the probability that the first event of a uniform causal order of a finite set `D`, which contains the causes of its elements, lies in a given bounded region tends to `0` as the number of elements of `D` grows, uniformly in `D`. Here `a` need not be monotone. |

The four cases of the first theorem are:

1. there is a future horizon: light travels only a finite comoving distance in the whole future;
2. `ℓ` is unbounded at late times;
3. `ϱ ≤ V^(1+ξ)` at late times, where `ξ > 0` depends on `d` only; the proof gives no value of `ξ`;
4. the expansion is nearly linear at late times, in the sense of Definition 1.3 of the earlier article cited below.

For `t > 0` they contain all powers `a = t^s` with `s ≥ 0` (case 2 for `s < 1`, case 3 for `s = 1`, case 1 for
`s > 1`), `a = e^(Ht)` with `H > 0` (case 1), and `a = t (log(e + t))^α` with `α ≥ 0` (case 3). That these
expansions belong to these cases is a short computation on paper; only `a = 1`, `a = t` and `a = e^t` are treated in Lean.

The proofs contain no `sorry` and use only the three standard axioms of Lean: `propext`, `Classical.choice` and
`Quot.sound`. The two `sorry` in `Challenge.lean` are deliberate: that file only states the theorems, and
`Solution.lean` proves them. The library also proves that the random events exist (`exists_sprinkling`).

## What is not formalized

- Theorem A for the other expansions: those without a horizon and with `ℓ` bounded at late times for which `ϱ` exceeds
  `V^(1+ξ)` at arbitrarily late times, unless they are nearly linear at late times.
- The form `∫ t dt / a² < ∞` of the condition, and the other equivalent forms.
- Theorems B, C and D and all other results of the article.
- The fact that the order used here is the causal order of the Lorentzian metric. The order is defined
  directly: `(t, x)` comes before `(t', x')` if `t ≤ t'` and `|x' - x| ≤ ∫ ds / a(s)` from `t` to `t'`.
  In the same way, the spacetime volume is defined as `a(t)^d dt dx`.

The Lean proof is not a transcription of the proof of the article. Where the blur is infinite, the article proves that
a birth in parallel is unique and deduces that there is no list; the Lean proof shows directly that there is none.

## How to read the statements

Read only [`Challenge.lean`](Challenge.lean): it contains all the definitions and the two
statements, and it uses Mathlib alone. [`Solution.lean`](Solution.lean) has the same statements with their proofs.
The library is in [`UniverseBirth/`](UniverseBirth). It contains and extends the library of the earlier project
[infinite-universe-birth-lean](https://github.com/b-vignali/infinite-universe-birth-lean). In its comments,
"Theorem A" and "Theorem B" are those of the earlier article, unless the text says otherwise.

| Folder | Content |
| --- | --- |
| `NoPeaks` | the criterion in case 3, and in the four cases (`Expanding.lean`); outline in `Outline.lean` |
| `TooSlow` | Theorem 4.1, and case 2 |
| `Horizon` | case 1 |
| `Threshold` | case 4: `Birth` for existence, `NoBirth` for nonexistence |
| `Basic` | definitions, Poisson processes, limits of uniform orders, examples |
| `OrderPolytope`, `LinearExtension` | volumes of order polytopes, contraction inequality for the first element |
| `Labeling`, `Volume` | increasing labelings of random events, volumes and concentration |
| `OneStep`, `Supersolution` | one step of the descent under a barrier, and the barriers |
| `NoFirstEvent` | Theorem A of the earlier article |

## How to verify

Install [elan](https://github.com/leanprover/elan), then run in this folder:

```text
lake exe cache get
lake build
```

`lake build` takes about 10 minutes on 4 cores, after the download of the Mathlib cache, on a machine with 16 GB
of memory. The versions are fixed: Lean 4.36.0, Mathlib v4.36.0, Tau Ceti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.

To check that the statements of `Solution.lean` are those of `Challenge.lean`, with the kernel of Lean and
two independent kernels (Linux, with `bubblewrap` installed):

```text
./scripts/verify-comparator.sh
```

This comparison passes, and the kernel of Lean, `nanoda` and `con-ron` accept the proofs. It takes about 8 minutes
and up to 8 GB of memory.

## Earlier work and credits

- **The earlier article**: B. Vignali, *How the expansion of space shapes order-invariant and Gibbs measures on sprinkled causal sets* (2026), https://doi.org/10.5281/zenodo.25733559, and its Lean proofs,
  https://doi.org/10.5281/zenodo.25733561. Cases 1 and 4 are its Theorem B, proved there.
- **Order-invariant measures** come from G. Brightwell and M. Łuczak, *Order-invariant measures on causal sets*,
  Ann. Appl. Probab. 21 (2011), arXiv:0901.0240, and *Order-invariant measures on fixed causal sets*, Combin.
  Probab. Comput. 21 (2012), arXiv:0901.0242.
- **[Mathlib](https://github.com/leanprover-community/mathlib4)** provides the mathematics on which all this rests.
- **[Tau Ceti](https://github.com/TauCetiProject/tauceti)** (Apache 2.0) provides the existence of Poisson random
  measures, the Brunn–Minkowski inequality and McDiarmid's inequality. Other Lean
  libraries also prove the existence of Poisson processes.
- **Contraction inequality** (`UniverseBirth.contraction`): for finite orders, the inequality for the first element was also
  proved in Lean by I-Fei Chiang, *Proofs of the 1/3–2/3 Conjecture at Widths Three and Four* (13 December 2026),
  https://doi.org/10.5281/zenodo.25130210, in the dual form for the last element (`volume_filter_last`). That proof is by
  induction. The proof here is independent and uses the FKG inequality; no code was taken from that work.
- The scripts in `scripts/` and the workflow come from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate).

## Use of AI tools

The Lean code was written with an AI system (Claude Opus 5.6, Anthropic) under the direction and responsibility
of the author. The formal statements were compared with those of the article by a second AI system (ChatGPT, OpenAI), which did
not check the proofs: these are checked by Lean. No human specialist has reviewed the formalization.

## How to cite

Please cite the article and this software (see [`CITATION.cff`](CITATION.cff)):

- B. Vignali, *An existence criterion for order-invariant measures on sprinkled causal sets in flat expanding universes*,
  Zenodo (2026), https://doi.org/10.5281/zenodo.25778280.
- B. Vignali, *Lean 4 formalization of "An existence criterion for order-invariant measures on sprinkled causal sets in flat expanding universes"*, version 1.0.0, Zenodo (2026),
  https://doi.org/10.5281/zenodo.25778624.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
