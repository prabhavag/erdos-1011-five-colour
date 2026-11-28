module

public import R5Kernel.SmallCycleEndpoint
public import EightModels

/-! # Eight-vertex residuals with a labelled seven-cycle

An internal chord of the seven-cycle creates a triangle or a pentagon.
For the chordless cycle, the neighbourhood of the eighth vertex determines
the remaining edges. Each of the 128 neighbourhoods is checked below.
-/

@[expose] public section

namespace Erdos1011.Extension.EightModels
open SimpleGraph

private abbrev c7 := Erdos1011.cycleGraph 8 7
private abbrev c5 := Erdos1011.cycleGraph 8 5

private def perm : Fin 21 → Fin 8 → Fin 8 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 6, 5, 4, 3, 2, 1, 7],
  ![1, 2, 3, 4, 5, 6, 0, 7],
  ![1, 0, 6, 5, 4, 3, 2, 7],
  ![2, 3, 4, 5, 6, 0, 1, 7],
  ![2, 1, 0, 6, 5, 4, 3, 7],
  ![3, 4, 5, 6, 0, 1, 2, 7],
  ![3, 2, 1, 0, 6, 5, 4, 7],
  ![4, 5, 6, 0, 1, 2, 3, 7],
  ![4, 3, 2, 1, 0, 6, 5, 7],
  ![5, 6, 0, 1, 2, 3, 4, 7],
  ![5, 4, 3, 2, 1, 0, 6, 7],
  ![6, 0, 1, 2, 3, 4, 5, 7],
  ![6, 5, 4, 3, 2, 1, 0, 7],
  ![0, 1, 2, 3, 7, 4, 5, 6],
  ![1, 2, 3, 4, 7, 5, 6, 0],
  ![2, 3, 4, 5, 7, 6, 0, 1],
  ![3, 4, 5, 6, 7, 0, 1, 2],
  ![4, 5, 6, 0, 7, 1, 2, 3],
  ![5, 6, 0, 1, 7, 2, 3, 4],
  ![6, 0, 1, 2, 7, 3, 4, 5]]


private theorem bij : ∀ p, Function.Bijective (perm p) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

private inductive Witness where
  | tri (i j k : Fin 8)
  | iso (t : Fin 145) (p : Fin 21)
  | pent (p : Fin 21)
  deriving Inhabited

private def data : Array Witness := #[
  .iso 142 0, .iso 143 0, .iso 143 2, .tri 0 1 7, .iso 143 4, .iso 144 0, .tri 1 2 7, .tri 0 1 7,
  .iso 143 6, .pent 14, .iso 144 2, .tri 0 1 7, .tri 2 3 7, .tri 2 3 7, .tri 1 2 7, .tri 0 1 7,
  .iso 143 8, .pent 18, .pent 15, .tri 0 1 7, .iso 144 4, .pent 18, .tri 1 2 7, .tri 0 1 7,
  .tri 3 4 7, .tri 3 4 7, .tri 3 4 7, .tri 0 1 7, .tri 2 3 7, .tri 2 3 7, .tri 1 2 7, .tri 0 1 7,
  .iso 143 10, .iso 144 1, .pent 19, .tri 0 1 7, .pent 16, .pent 16, .tri 1 2 7, .tri 0 1 7,
  .iso 144 6, .pent 14, .pent 19, .tri 0 1 7, .tri 2 3 7, .tri 2 3 7, .tri 1 2 7, .tri 0 1 7,
  .tri 4 5 7, .tri 4 5 7, .tri 4 5 7, .tri 0 1 7, .tri 4 5 7, .tri 4 5 7, .tri 1 2 7, .tri 0 1 7,
  .tri 3 4 7, .tri 3 4 7, .tri 3 4 7, .tri 0 1 7, .tri 2 3 7, .tri 2 3 7, .tri 1 2 7, .tri 0 1 7,
  .iso 143 12, .tri 0 6 7, .iso 144 3, .tri 0 1 7, .pent 20, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7,
  .pent 17, .tri 0 6 7, .pent 17, .tri 0 1 7, .tri 2 3 7, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7,
  .iso 144 8, .tri 0 6 7, .pent 15, .tri 0 1 7, .pent 20, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7,
  .tri 3 4 7, .tri 0 6 7, .tri 3 4 7, .tri 0 1 7, .tri 2 3 7, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7,
  .tri 5 6 7, .tri 0 6 7, .tri 5 6 7, .tri 0 1 7, .tri 5 6 7, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7,
  .tri 5 6 7, .tri 0 6 7, .tri 5 6 7, .tri 0 1 7, .tri 2 3 7, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7,
  .tri 4 5 7, .tri 0 6 7, .tri 4 5 7, .tri 0 1 7, .tri 4 5 7, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7,
  .tri 3 4 7, .tri 0 6 7, .tri 3 4 7, .tri 0 1 7, .tri 2 3 7, .tri 0 6 7, .tri 1 2 7, .tri 0 1 7]


private def tag (m : Fin 128) : Witness := data[m.val]?.getD default

private def good (m : Fin 128) : Prop :=
  let H := heptagon m.val
  match tag m with
  | .tri i j k => H.Adj i j ∧ H.Adj i k ∧ H.Adj j k
  | .iso t p => ∀ i j, (core t).Adj i j ↔ H.Adj (perm p i) (perm p j)
  | .pent p => ∀ i j, c5.Adj i j → H.Adj (perm p i) (perm p j)

private instance (m : Fin 128) : Decidable (good m) := by
  unfold good
  cases tag m <;> dsimp only <;> infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem all_good : ∀ m : Fin 128, good m := by decide +kernel

private theorem chord (i j : Fin 8) (hi : i.val < 7) (hj : j.val < 7)
    (hn : i ≠ j) (h : ¬c7.Adj i j) :
    (∃ k, c7.Adj i k ∧ c7.Adj j k) ∨
    ∃ p : Fin 21, ∀ x y, c5.Adj x y → c7.Adj (perm p x) (perm p y) ∨
      (perm p x = i ∧ perm p y = j) ∨ (perm p x = j ∧ perm p y = i) := by
  revert i j
  decide +kernel

private def pack (g : Fin 7 → Bool) : Fin 128 :=
  (BitVec.ofBoolListLE (List.ofFn g)).toFin

private theorem pack_bit (g : Fin 7 → Bool) (i : Fin 7) : (pack g).val.testBit i.val = g i := by
  change (BitVec.ofBoolListLE (List.ofFn g)).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

private theorem chordless (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj] (hc : c7 ≤ H)
    (back : ∀ i j : Fin 8, i.val < 7 → j.val < 7 → H.Adj i j → c7.Adj i j) :
    ∃ m : Fin 128, H = heptagon m.val := by
  let g (i : Fin 7) := decide (H.Adj (i.castLE (by decide : 7 ≤ 8)) 7)
  let m := pack g
  refine ⟨m, ?_⟩
  apply SimpleGraph.ext
  funext x y
  apply propext
  have ordered (i j : Fin 8) (hij : i < j) : H.Adj i j ↔ (heptagon m.val).Adj i j := by
    by_cases hj : j.val < 7
    · have hi : i.val < 7 := lt_trans hij hj
      have h : H.Adj i j ↔ c7.Adj i j := ⟨back i j hi hj, fun h => hc h⟩
      rw [h]
      have strip : ∀ i j : Fin 8, i < j → j.val < 7 → (c7.Adj i j ↔
          (heptagon 0).Adj i j) := by decide +kernel
      rw [strip i j hij hj]
      simp [heptagon, fromRel_adj, heptagonLink, hj, hi]
    · have jj : j = 7 := Fin.ext (by omega)
      subst j
      let k : Fin 7 := ⟨i.val, by omega⟩
      have hbit := pack_bit g k
      change m.val.testBit i.val = decide (H.Adj i 7) at hbit
      simp [heptagon, fromRel_adj, heptagonLink, hij, (ne_of_lt hij), not_lt_of_ge hij.le, hbit]
  rcases lt_trichotomy x y with h | rfl | h
  · exact ordered _ _ h
  · simp
  · simpa only [H.adj_comm y, (heptagon m.val).adj_comm y] using ordered _ _ h

/-- A triangle-free extension of a seven-cycle admits a pentagon labelling or
is isomorphic to one of the three heptagon entries of the catalogue. -/
theorem split_heptagon (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj] (ht : H.CliqueFree 3)
    (hc : Erdos1011.cycleGraph 8 7 ≤ H) :
    (∃ e : Fin 8 ≃ Fin 8, ∀ i j, (Erdos1011.cycleGraph 8 5).Adj i j → H.Adj (e i) (e j)) ∨
      ∃ (t : Fin 145) (e : Fin 8 ≃ Fin 8), ∀ i j, (core t).Adj i j ↔ H.Adj (e i) (e j) := by
  classical
  by_cases existsChord : ∃ i j : Fin 8, i.val < 7 ∧ j.val < 7 ∧ H.Adj i j ∧ ¬ c7.Adj i j
  · obtain ⟨i, j, hi, hj, hadj, hn⟩ := existsChord
    rcases chord i j hi hj hadj.ne hn with ⟨k, hik, hjk⟩ | ⟨p, h⟩
    · exact (ht _ (is3Clique_triple_iff.mpr ⟨hadj, hc hik, hc hjk⟩)).elim
    · refine Or.inl ⟨Equiv.ofBijective (perm p) (bij p), ?_⟩
      intro x y hxy
      change H.Adj (perm p x) (perm p y)
      rcases h x y hxy with h1 | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hc h1
      · simpa only [hx, hy] using hadj
      · simpa only [hx, hy] using hadj.symm
  · obtain ⟨m, rfl⟩ := chordless H hc (fun i j hi hj ha =>
      by_contra fun hn => existsChord ⟨i,j,hi,hj,ha,hn⟩)
    have h := all_good m
    unfold good at h
    dsimp only at h
    generalize he : tag m = w at h
    cases w with
    | tri i j k => exact (ht _ (is3Clique_triple_iff.mpr h)).elim
    | iso t p => exact Or.inr ⟨t, Equiv.ofBijective (perm p) (bij p), h⟩
    | pent p => exact Or.inl ⟨Equiv.ofBijective (perm p) (bij p), h⟩

end Erdos1011.Extension.EightModels
