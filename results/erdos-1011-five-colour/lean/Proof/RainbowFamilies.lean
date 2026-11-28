module

public import PackingSurplus
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Bounding the support surplus by the rainbow supports forced by residual colourings. -/

@[expose] public section

namespace Erdos1011.Packing.SevenRainbow

abbrev Family := Finset (Finset (Fin 7))

def supports (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] : Family :=
  Finset.univ.filter fun I : Finset (Fin 7) ↦ I.Nonempty ∧ H.IsIndepSet (I : Set (Fin 7))

def Rich (H : SimpleGraph (Fin 7)) (A : Family) : Prop :=
  ∀ c : H.Coloring (Fin 3), ∃ I ∈ A, ∀ d : Fin 3, ∃ v ∈ I, c v = d

def positive (X U : Family) : ℕ :=
  ∑ J ∈ U, (J.card - supportHits X J)

def negative (X Y : Family) : ℕ :=
  ∑ J ∈ Y, (supportHits X J - J.card)

/-- Dropping all left supports outside X can only increase surplus. On the right,
every required support with negative contribution can be charged to the bound. -/
theorem bound_of_required {A B U X Y : Family} (hcompat : DegreeCompatible A B)
    (hBU : B ⊆ U) (hX : X ⊆ A) (hY : Y ⊆ B) {e q : ℕ} (he : e ≤ q)
    (h : e + supportWeight X + positive X U ≤ q + negative X Y) :
    e + supportSurplus A B ≤ q := by
  have hremove := supportSurplus_le_supportSurplus_subset hX
    (fun I hI ↦ hcompat.1 I (Finset.mem_sdiff.mp hI).1)
  have hys : negative X Y ≤ negative X B := Finset.sum_le_sum_of_subset hY
  have hbs : positive X B ≤ positive X U := Finset.sum_le_sum_of_subset hBU
  have heq : supportWeight B + negative X B = supportCross X B + positive X B := by
    unfold supportWeight negative supportCross positive
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    omega
  change supportSurplus A B ≤ supportWeight X + supportWeight B - supportCross X B at hremove
  omega

private theorem flip_surplus (A B : Family) : supportSurplus B A = supportSurplus A B := by
  simp only [supportSurplus, supportCross_symm (𝒜 := B) (ℬ := A), Nat.add_comm (supportWeight B)]

def decode (m : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter fun v ↦ m.testBit v.val

def paint (c : ℕ) (v : Fin 7) : Fin 3 := ⟨(c / 3 ^ v.val) % 3, by omega⟩

def rainbow (c : ℕ) (J : Finset (Fin 7)) : Prop :=
  ∀ d : Fin 3, ∃ v ∈ J, paint c v = d

instance (c : ℕ) (J : Finset (Fin 7)) : Decidable (rainbow c J) := by
  unfold rainbow
  infer_instance

/-- A branch names a three-colouring and lists the rainbow supports on the chosen side.
Each child points to the next row, with zero denoting a numerical leaf. -/
structure Node where
  right : Bool
  colour : ℕ
  children : List (ℕ × ℕ)
  deriving Inhabited

def proper (H : SimpleGraph (Fin 7)) (c : ℕ) : Prop :=
  ∀ i j, H.Adj i j → paint c i ≠ paint c j

instance (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] (c : ℕ) : Decidable (proper H c) := by
  unfold proper
  infer_instance

def covers (U : Family) (n : Node) : Prop :=
  ∀ J ∈ U, rainbow n.colour J → ∃ p ∈ n.children, decode p.1 = J

instance (U : Family) (n : Node) : Decidable (covers U n) := by
  unfold covers
  infer_instance

def leaf (e q : ℕ) (U X Y : Family) : Bool :=
  e + supportWeight X + positive X U ≤ q + negative X Y ||
    e + supportWeight Y + positive Y U ≤ q + negative Y X

private theorem leaf_sound {A B U X Y : Family} (hA : A ⊆ U) (hB : B ⊆ U)
    (hAB : DegreeCompatible A B) (hX : X ⊆ A) (hY : Y ⊆ B)
    {e q : ℕ} (he : e ≤ q) (hc : leaf e q U X Y = true) : e + supportSurplus A B ≤ q := by
  simp [leaf] at hc
  rcases hc with l | r
  · exact bound_of_required hAB hB hX hY he l
  · rw [← flip_surplus A B]
    exact bound_of_required ⟨hAB.2, hAB.1⟩ hA hY hX he r

/-- If the distinguished support is absent from B, its positive contribution drops
out. If present, degree compatibility forces a selected left support meeting it. -/
def rescue (e q : ℕ) (U X Y : Family) (K : Finset (Fin 7)) : Bool :=
  decide (K.Nonempty ∧ e + supportWeight X + positive X (U.erase K) ≤ q + negative X Y ∧
    ∀ I ∈ U, ¬Disjoint I K → leaf e q U (insert I X) (insert K Y) = true)

private theorem rescue_sound {A B U X Y : Family} {K : Finset (Fin 7)}
    (hA : A ⊆ U) (hB : B ⊆ U) (hAB : DegreeCompatible A B) (hX : X ⊆ A) (hY : Y ⊆ B)
    {e q : ℕ} (he : e ≤ q) (hc : rescue e q U X Y K = true) : e + supportSurplus A B ≤ q := by
  obtain ⟨hne, hdrop, hhit⟩ := of_decide_eq_true hc
  by_cases hKB : K ∈ B
  · have hex : ∃ I ∈ A, ¬Disjoint I K := by
      by_contra! hnone
      have hzero : supportHits A K = 0 :=
        Finset.sum_eq_zero fun I hI ↦ by simp [hnone I hI]
      have hpos := Finset.card_pos.mpr hne
      have hdom := hAB.2 K hKB
      omega
    obtain ⟨I, hIA, hi⟩ := hex
    exact leaf_sound hA hB hAB (Finset.insert_subset hIA hX) (Finset.insert_subset hKB hY)
      he (hhit I (hA hIA) hi)
  · apply bound_of_required hAB _ hX hY he hdrop
    intro J hj
    exact Finset.mem_erase.mpr ⟨fun h ↦ hKB (h ▸ hj), hB hj⟩

def check (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] (e q : ℕ) (U : Family)
    (nodes : Array Node) : ℕ → ℕ → Family → Family → Bool
  | 0, _, _, _ => false
  | fuel + 1, ix, X, Y =>
    if ix = 0 then
      leaf e q U X Y || rescue e q U X Y (decode 32) || rescue e q U X Y (decode 64)
    else
      let n := nodes[ix - 1]?.getD default
      decide (proper H n.colour) && decide (covers U n) &&
        n.children.all fun p ↦
          if n.right then check H e q U nodes fuel p.2 X (insert (decode p.1) Y)
          else check H e q U nodes fuel p.2 (insert (decode p.1) X) Y

/-- Every feasible pair of families follows at least one child of each colouring branch. -/
theorem check_sound {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj] {A B U : Family}
    (hA : A ⊆ U) (hB : B ⊆ U) (hAB : DegreeCompatible A B)
    (hrA : Rich H A) (hrB : Rich H B) {e q : ℕ} (he : e ≤ q) (nodes : Array Node)
    {fuel ix : ℕ} {X Y : Family} (hX : X ⊆ A) (hY : Y ⊆ B)
    (hc : check H e q U nodes fuel ix X Y = true) : e + supportSurplus A B ≤ q := by
  induction fuel generalizing ix X Y with
  | zero => simp [check] at hc
  | succ fuel ih =>
    by_cases hi : ix = 0
    · subst ix
      change ((leaf e q U X Y || rescue e q U X Y (decode 32)) ||
        rescue e q U X Y (decode 64)) = true at hc
      simp only [Bool.or_eq_true] at hc
      rcases hc with (h | h) | h
      · exact leaf_sound hA hB hAB hX hY he h
      · exact rescue_sound hA hB hAB hX hY he h
      · exact rescue_sound hA hB hAB hX hY he h
    · let n := nodes[ix - 1]?.getD default
      simp only [check, ite_eq_right hi, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hproper, hall⟩, hchildren⟩ := hc
      let c : H.Coloring (Fin 3) := ⟨paint n.colour, fun {i j} hij ↦ hproper i j hij⟩
      by_cases right : n.right = true
      · obtain ⟨J, hJB, hJ⟩ := hrB c
        obtain ⟨p, hp, hmask⟩ := hall J (hB hJB) hJ
        have hnext := List.all_eq_true.mp hchildren p hp
        change (if n.right then _ else _) = true at hnext
        rw [ite_eq_left right] at hnext
        apply ih hX _ hnext
        exact Finset.insert_subset (hmask ▸ hJB) hY
      · obtain ⟨J, hJA, hJ⟩ := hrA c
        obtain ⟨p, hp, hmask⟩ := hall J (hA hJA) hJ
        have hnext := List.all_eq_true.mp hchildren p hp
        change (if n.right then _ else _) = true at hnext
        rw [ite_eq_right right] at hnext
        apply ih _ hY hnext
        exact Finset.insert_subset (hmask ▸ hJA) hX

end Erdos1011.Packing.SevenRainbow
