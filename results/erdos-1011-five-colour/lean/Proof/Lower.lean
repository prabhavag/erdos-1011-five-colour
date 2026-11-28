module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Thresholds
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Mycielski
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# A lower bound for the five-colour triangle-forcing threshold

The double Mycielski graph of the five-cycle has 23 vertices and 71 edges.
Duplicating two adjacent vertices of degrees 11 and 6 gives a triangle-free
five-chromatic graph with $\lfloor(n-6)^2/4\rfloor+5$ edges.
See also [K. Kitamura's construction](https://github.com/KitaKen1/erdos-1011-lean/blob/c1a089df40579aa3cb1dc3f22c588834691d7176/lean-r5/R5Kernel/Parts/M003.lean).
-/

@[expose] public section

namespace Erdos1011.Five
open SimpleGraph

private abbrev Layer (V : Type) := Option (V ⊕ V)
private abbrev Seed := Layer (Layer (Fin 5))
private abbrev seed : SimpleGraph Seed := (cycleGraph 5).mycielski.mycielski
private def apex : Seed := none
private def shadow : Seed := some (.inr none)

private instance {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.mycielski.Adj := by
  rintro (_ | (_ | _)) (_ | (_ | _)) <;> dsimp [mycielski, mycielskiAdj] <;> infer_instance

private def indicator (u v : Seed) : ℕ := if seed.Adj u v then 1 else 0

private lemma indicator_symm (u v : Seed) : indicator u v = indicator v u := by
  simp only [indicator, seed.adj_comm]

private lemma cycle_triangle_free : (cycleGraph 5).CliqueFree 3 := by
  have h : ∀ u v w : Fin 5, (cycleGraph 5).Adj u v → (cycleGraph 5).Adj u w →
      ¬ (cycleGraph 5).Adj v w := by decide +kernel
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
  exact h u v w huv huw hvw

private lemma seed_chromatic : seed.chromaticNumber = 5 := by
  have h : (cycleGraph 5).chromaticNumber = (3 : ℕ∞) :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  exact chromaticNumber_mycielski (k := 4) (chromaticNumber_mycielski (k := 3) h)

private abbrev Copies (x y : ℕ) := Seed ⊕ (Fin x ⊕ Fin y)

private def original {x y : ℕ} : Copies x y → Seed
  | .inl u => u
  | .inr (.inl _) => apex
  | .inr (.inr _) => shadow

private abbrev blowup (x y : ℕ) := seed.comap (original (x := x) (y := y))

private lemma sum_original (x y : ℕ) (f : Seed → ℕ) :
    (∑ v : Copies x y, f (original v)) = (∑ u, f u) + x * f apex + y * f shadow := by
  simp [Fintype.sum_sum_type, original, Nat.add_assoc]

private lemma degree_sum (x y : ℕ) (v : Copies x y) :
    (blowup x y).degree v = ∑ w : Copies x y, indicator (original v) (original w) := by
  change ((blowup x y).neighborFinset v).card = _
  rw [neighborFinset_eq_filter, Finset.card_filter]
  rfl

private lemma edge_count (x y : ℕ) :
    (blowup x y).edgeFinset.card = (x + 6) * (y + 11) + 5 := by
  let d (v : Seed) := ∑ w : Seed, indicator v w
  have hd : (∑ v : Seed, d v) = 142 := by decide +kernel
  have ha : d apex = 11 := by decide +kernel
  have hb : d shadow = 6 := by decide +kernel
  have hab : indicator apex shadow = 1 := by decide +kernel
  have haa : indicator apex apex = 0 := by decide +kernel
  have hbb : indicator shadow shadow = 0 := by decide +kernel
  have hh := (blowup x y).sum_degrees_eq_twice_card_edges
  simp_rw [degree_sum, sum_original] at hh
  change (∑ v : Copies x y, (d (original v) +
    x * indicator (original v) apex + y * indicator (original v) shadow)) = _ at hh
  simp_rw [indicator_symm _ apex, indicator_symm _ shadow] at hh
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_original, sum_original, sum_original] at hh
  change (∑ v, d v) + x * d apex + y * d shadow +
    x * (d apex + x * indicator apex apex + y * indicator apex shadow) +
    y * (d shadow + x * indicator shadow apex + y * indicator shadow shadow) = _ at hh
  rw [indicator_symm shadow apex, hd, ha, hb, hab, haa, hbb] at hh
  linarith only [hh]

private lemma triangle_free_of_hom {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hH : H.CliqueFree 3) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
  exact hH _ (is3Clique_triple_iff.mpr ⟨f.map_adj huv, f.map_adj huw, f.map_adj hvw⟩)

private lemma balanced_product (t : ℕ) : (t / 2) * (t - t / 2) = t ^ 2 / 4 := by
  obtain ⟨q, rfl | rfl⟩ : ∃ q, t = 2 * q ∨ t = 2 * q + 1 := ⟨t / 2, by omega⟩
  · have he : (2 * q) ^ 2 = 4 * (q * q) := by ring
    simp [he, show 2 * q - q = q by omega]
  · have he : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    rw [he]
    have hq : (2 * q + 1) / 2 = q := by omega
    rw [hq]
    have hs : 2 * q + 1 - q = q + 1 := by omega
    rw [hs]
    omega

/-- At every order $n\ge27$ there is a triangle-free graph of chromatic number at least
five with $\lfloor(n-6)^2/4\rfloor+5$ edges. -/
theorem lower_witness {n : ℕ} (hn : 27 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ 5 ≤ G.chromaticNumber ∧
      G.edgeSet.ncard = (n - 6) ^ 2 / 4 + 5 := by
  let t := n - 6
  let x := t / 2 - 6
  let y := t - t / 2 - 11
  have hx : x + 6 = t / 2 := by dsimp [x, t]; omega
  have hy : y + 11 = t - t / 2 := by dsimp [y, t]; omega
  have hv : Fintype.card (Copies x y) = n := by
    simp [Copies, Seed, Layer, x, y, t]
    omega
  let G := (blowup x y).overFin hv
  let e : blowup x y ≃g G := (blowup x y).overFinIso hv
  let f : seed →g blowup x y := ⟨Sum.inl, fun h => h⟩
  refine ⟨G, triangle_free_of_hom e.symm.toHom (triangle_free_of_hom (Hom.comap _ _)
    cycle_triangle_free.mycielski.mycielski), ?_, ?_⟩
  · rw [← seed_chromatic]
    exact chromaticNumber_mono_of_hom (e.toHom.comp f)
  · classical
    rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card, ← e.card_edgeFinset_eq,
      edge_count, hx, hy, balanced_product]

/-- The least forcing threshold is at least $\lfloor(n-6)^2/4\rfloor+6$ for $n\ge27$. -/
theorem lower {n m : ℕ} (hn : 27 ≤ n) (hm : m ∈ thresholds 5 n) :
    (n - 6) ^ 2 / 4 + 6 ≤ m := by
  obtain ⟨G, htri, hχ, he⟩ := lower_witness hn
  have h : ¬ m ≤ G.edgeSet.ncard := fun h => hm G h hχ htri
  omega

/-- The witness reduces the exact threshold to a universal upper bound on edges. -/
theorem isLeast_iff_edge_bound {n : ℕ} (hn : 27 ≤ n) :
    IsLeast (thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) ↔
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → 5 ≤ G.chromaticNumber →
        G.edgeSet.ncard ≤ (n - 6) ^ 2 / 4 + 5 := by
  constructor
  · intro h G htri hχ
    by_contra! hlarge
    exact h.1 G (by omega) hχ htri
  · intro upper
    refine ⟨?_, fun _ => lower hn⟩
    intro G hm hχ htri
    have := upper G htri hχ
    omega

end Erdos1011.Five
