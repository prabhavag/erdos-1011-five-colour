module

meta import R5Kernel.Audit
public import From47

/-!
# The five-colour triangle-forcing threshold

The public theorem is `Erdos1011.Five.exact_ge47`. This example checks its
statement, and the command below checks the transitive axioms of the proof.
-/

@[expose] public section

example {n : ℕ} (hn : 47 ≤ n) :
    IsLeast (Erdos1011.thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) :=
  Erdos1011.Five.exact_ge47 hn

run_cmd R5Kernel.checkStandardAxioms ``Erdos1011.Five.exact_ge47
