# Erdős problem 1011 with five colours

For every integer $n\ge47$, the least edge count that forces a triangle in every
$n$-vertex graph of chromatic number at least five is

$$\left\lfloor\frac{(n-6)^2}{4}\right\rfloor+6.$$

The extension in this project covers orders 47 through 79. Kenta Kitamura
proved the result for every order from 80 onward. Erdős’s general problem asks
for the threshold across all chromatic numbers and orders.
[Problem statement](https://www.erdosproblems.com/1011) ·
[Kitamura’s theorem](https://github.com/KitaKen1/erdos-1011-lean/tree/c1a089df40579aa3cb1dc3f22c588834691d7176)

## Lean theorem

```lean
import Erdos1011Ge47

example {n : ℕ} (hn : 47 ≤ n) :
    IsLeast (Erdos1011.thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) :=
  Erdos1011.Five.exact_ge47 hn
```

The definition of `thresholds` quantifies over simple graphs on `Fin n` and
uses natural-number edge counts. The formula’s division is natural-number
division. [Definition](Proof/Thresholds.lean) · [Proof](Proof/From47.lean)

## Build

With [elan](https://github.com/leanprover/elan) installed, run these commands
in the repository root.

```sh
lake exe cache get
lake build
```

The toolchain file selects Lean 4.37.0-rc1. The Lake manifest pins Mathlib and
its dependencies. The Mathlib cache supplies compiled dependencies. Lake
elaborates the project’s Lean sources, including the finite certificates and
the imported lemmas from Kitamura’s proof. The final module checks the theorem’s transitive
axioms. Its audit prints

```text
R5_KERNEL_PASS Erdos1011.Five.exact_ge47: standard=3, extra=0, sorryAx=0
```

The three standard axioms are `propext`, `Classical.choice` and `Quot.sound`.
To repeat the public audit after the build, run `lake env lean Erdos1011Ge47.lean`.

## Statement checked by Comparator

The Challenge states the five-colour case directly in terms of edges, chromatic
number, and the absence of a triangle. The Solution proves the same statement
using `Erdos1011.Five.exact_ge47`. The original proof on Lean 4.33.1 is
available at its immutable revision.
[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Original proof](https://github.com/prabhavag/erdos-1011-five-colour/tree/2dfbb57f2387bd73f4f0798330b1c67131d57828)

## Proof outline

Duplicating two adjacent vertices in the double Mycielski graph of the pentagon
gives a triangle-free graph of chromatic number five with one fewer edge
than the threshold. For the upper bound, take an extremal graph and an edge
maximizing the sum of its endpoint degrees. Kitamura’s reduction and the
degree sum constrain the number of vertices outside the two neighbourhoods.
The new proof bounds the contribution of the remaining seven- through
eleven-vertex residual graphs using independent sets, three-colourings and
finite counting certificates. [Lower bound](Proof/Lower.lean) ·
[Reduction](Proof/UpperReduction.lean) · [Seven vertices](Proof/SevenConclusion.lean) ·
[Eight vertices](Proof/EightDenseCatalogue.lean) · [Larger residuals](Proof/ExteriorBudget.lean)

## Registry status

The project includes a Challenge, Solution and manually dispatched mechanical
preflight for Palomar. Its configuration pins the verification pipeline and
runs it against the selected commit. [Workflow](.github/workflows/palomar-preflight.yml) ·
[Submission rules](https://palomar-registry.org/how-to-submit)

## Sources and AI use

The project ports the modules from Kitamura’s extremal reduction that this
proof uses. From order 76 the local residual bounds hold uniformly as the
available edge margin grows with the number of vertices. The Mycielski module
and the threshold definition are adapted from Formal Conjectures.
[Large-order argument](Proof/UpperInterval.lean)
The new proof and its finite certificates were developed with OpenAI Codex.
Kitamura separately reports assistance from OpenAI Codex and ChatGPT Astra on
the upstream work. The verification described here is Lean kernel checking.
[Upstream disclosure](https://github.com/KitaKen1/erdos-1011-lean/blob/c1a089df40579aa3cb1dc3f22c588834691d7176/README.md#ai-usage-disclosure) ·
[Source revisions and attribution](NOTICE) · [Apache License 2.0](LICENSE)
