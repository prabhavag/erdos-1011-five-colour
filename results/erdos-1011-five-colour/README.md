# Erdős #1011 · How many edges force a triangle?

Suppose a simple graph on $n$ vertices needs at least five colours to colour
its vertices so that adjacent vertices have different colours. How many edges
guarantee that three vertices form a triangle?

For every $n\ge 47$, the least such edge count is

$$f_5(n)=\left\lfloor\frac{(n-6)^2}{4}\right\rfloor+6.$$

**At 47 vertices, the answer is 426.** A triangle-free graph needing five
colours can have 425 edges. Every graph on 47 vertices needing at least five
colours and having 426 or more edges contains a triangle.

Kenta Kitamura proved the formula for $n\ge 80$. This proof extends it to the
33 orders from 47 through 79. The general question asks for the threshold
across chromatic numbers and orders and remains open.
[Erdős problem #1011](https://www.erdosproblems.com/1011) ·
[Kitamura’s theorem](https://github.com/KitaKen1/erdos-1011-lean/blob/c1a089df40579aa3cb1dc3f22c588834691d7176/lean-r5/R5Kernel/Final.lean#L6)

## Why the bound is sharp

**Build a graph one edge below the threshold.** Applying the Mycielski
construction twice to a pentagon gives a triangle-free graph with 23 vertices,
71 edges and chromatic number five. Pick two adjacent vertices of degrees 11
and 6. Add copies of each vertex with the same neighbours, including all
edges between the two sets of copies. At $n=47$, adding 14 copies of the first
vertex and 10 of the second gives $71+14\cdot11+10\cdot6+14\cdot10=425$ edges.
The copies can use their originals’ colours, and any triangle would project
to a triangle in the original graph. Choosing the two copy counts to balance
the factors in the edge count gives $f_5(n)-1$ edges for every $n\ge 47$.
[Construction and edge count](lean/Proof/Lower.lean)

**Show that one more edge forces a triangle.** Suppose a triangle-free graph
could beat that construction. Among the graphs with the most edges, choose
an edge whose endpoints have the largest combined degree. Each endpoint’s
neighbours form an independent set, and the two sets are disjoint. Combining
Kitamura’s reduction with degree bounds leaves seven to eleven vertices outside them. The proof
bounds the edges among those vertices and their connections back to the two
sets, using odd cycles, explicit colourings and finite counts checked by Lean.
The resulting bound is at most $f_5(n)-1$. From $n=76$ onward, a single
inequality completes the calculation for every order.
[Extremal reduction](lean/Proof/UpperReduction.lean) ·
[Finite cases](lean/Proof/From47.lean) · [Uniform inequality](lean/Proof/UpperInterval.lean)

## Verify the theorem

```lean
import Erdos1011Ge47

example {n : ℕ} (hn : 47 ≤ n) :
    IsLeast (Erdos1011.thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) :=
  Erdos1011.Five.exact_ge47 hn
```

`thresholds 5 n` is the set of edge counts that guarantee a triangle in this
class of graphs. `IsLeast` asserts both the guarantee and its sharpness.
Natural-number division supplies the floor in the formula.
[Threshold definition](lean/Proof/Thresholds.lean) ·
[Statement in graph terminology](../../Challenge.lean) · [Solution](../../Solution.lean)

With [elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root. They fetch the pinned Mathlib cache, build the
solution on Lean 4.37.0-rc1, and print the theorem’s axiom audit.

```sh
lake exe cache get
lake --wfail build Solution
lake env lean Erdos1011Ge47.lean
```

The audit reports only `propext`, `Classical.choice` and `Quot.sound`.
Palomar’s preflight and official mechanical verification passed for commit
`6cb08e8`. A public registry entry is pending.
[Verified snapshot](https://github.com/prabhavag/erdos-1011-five-colour/tree/6cb08e892d89f24cc06ef20e1d5664482f6b8277) ·
[Preflight](https://github.com/prabhavag/erdos-1011-five-colour/actions/runs/46086622888) ·
[Official verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46088384044)

## Credits

Prabhav Agrawal directed the project and maintains the extension. OpenAI
Codex developed the new Lean proof and finite certificates. The proof uses
Kitamura’s extremal reduction and support bounds, and adapts the threshold
definition and Mycielski graph module from Formal Conjectures. Kitamura documents
AI use in the upstream proof. [Upstream disclosure](https://github.com/KitaKen1/erdos-1011-lean/blob/c1a089df40579aa3cb1dc3f22c588834691d7176/README.md#ai-usage-disclosure) ·
[Source revisions and attribution](../../NOTICE) ·
[Original Lean 4.33.1 proof](https://github.com/prabhavag/erdos-1011-five-colour/tree/2dfbb57f2387bd73f4f0798330b1c67131d57828)
