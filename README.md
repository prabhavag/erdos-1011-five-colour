# Mathematical proofs in Lean

This repository preserves the original development of the five-colour result for Erdős #1011. The proof and new entries are maintained in [Formal Maths](https://github.com/prabhavag/formal-maths).

## Results

| Problem | What is proved | Verification |
| --- | --- | --- |
| [Erdős #1011 · How many edges force a triangle?](results/erdos-1011-five-colour/) | For graphs needing at least five colours, the sharp threshold is $\lfloor(n-6)^2/4\rfloor+6$ edges for every $n \ge 47$. Kitamura proved the formula for $n \ge 80$. | [Lean theorem](Solution.lean) · [Kernel checks](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46088384044) |

## Adding a result to Formal Maths

Give each result a directory under `results/` with a descriptive name. In its README, state the theorem and its scope, explain the main proof idea, and link the original problem, the Lean theorem, and the build instructions. Put the Lean sources in its `lean/` folder. Give the result its own Lake target so readers can build it independently, then add it to the table above.

Maintained by Prabhav Agrawal. Each entry credits its mathematical sources and describes how AI was used. [License](LICENSE) · [Source attributions](NOTICE)
