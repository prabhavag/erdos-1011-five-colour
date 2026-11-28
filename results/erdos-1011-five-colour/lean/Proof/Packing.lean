module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Tuple.Basic

/-! Certificate bounds for packing distinct independent supports in Erdős problem 1011. -/

@[expose] public section

namespace Erdos1011.Packing

/-- Number of selected items which meet a constraint. -/
def hitCount {α β : Type*} (items : Finset α) (hit : α → β → Bool) (j : β) : ℕ :=
  (items.filter fun i ↦ hit i j).card

/-- Price assigned to one item by the constraints it meets. -/
def charge {α β : Type*} (constraints : Finset β) (hit : α → β → Bool)
    (price : β → ℕ) (i : α) : ℕ :=
  ∑ j ∈ constraints, if hit i j then price j else 0

/-- A dual price bounds the scaled weight of every feasible selection. The correction
counts the part of each available item's weight left uncovered by the prices. -/
theorem price_bound {α β : Type*} {items selected : Finset α} {constraints : Finset β}
    (weight : α → ℕ) (hit : α → β → Bool) (cap price : β → ℕ) (scale : ℕ)
    (hsub : selected ⊆ items) (hcap : ∀ j ∈ constraints, hitCount selected hit j ≤ cap j) :
    scale * ∑ i ∈ selected, weight i ≤
      (∑ j ∈ constraints, cap j * price j) +
        ∑ i ∈ items, (scale * weight i - charge constraints hit price i) := by
  classical
  have hcharge : ∑ i ∈ selected, charge constraints hit price i ≤
      ∑ j ∈ constraints, cap j * price j := by
    unfold charge
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_filter]
    simpa [hitCount] using Nat.mul_le_mul_right (price j) (hcap j hj)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ selected, (charge constraints hit price i +
        (scale * weight i - charge constraints hit price i)) :=
      Finset.sum_le_sum fun _ _ ↦ by omega
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add hcharge (Finset.sum_le_sum_of_subset hsub)

/-- An unscaled bound from the half-integral prices in the finite certificates. -/
theorem weight_le_of_price {α β : Type*} {items selected : Finset α} {constraints : Finset β}
    (weight : α → ℕ) (hit : α → β → Bool) (cap price : β → ℕ) (allowance : ℕ)
    (hsub : selected ⊆ items) (hcap : ∀ j ∈ constraints, hitCount selected hit j ≤ cap j)
    (hcert : (∑ j ∈ constraints, cap j * price j) +
      (∑ i ∈ items, (2 * weight i - charge constraints hit price i)) < 2 * (allowance + 1)) :
    ∑ i ∈ selected, weight i ≤ allowance := by
  have := price_bound weight hit cap price 2 hsub hcap
  omega

/-- One exact-capacity step. A zero entry means unreachable. A positive entry is one
more than the largest weight found at that state. -/
def exactStep {α σ : Type*} (weight : α → ℕ) (previous : α → σ → Option σ)
    (i : α) (scores : σ → ℕ) (s : σ) : ℕ :=
  max (scores s) (match previous i s with
    | none => 0
    | some p => if scores p = 0 then 0 else weight i + scores p)

/-- The exact packing recurrence. The caller can materialize each finite table with
`store`; pointwise identity is the sole requirement used in the proof. -/
def exactTable {α σ : Type*} [DecidableEq σ] (weight : α → ℕ) (previous : α → σ → Option σ)
    (empty : σ) (store : (σ → ℕ) → σ → ℕ) (items : List α) : σ → ℕ :=
  items.foldr (fun i scores ↦ store (exactStep weight previous i scores))
    (fun s ↦ if s = empty then 1 else 0)

/-- Every sublist contributes its weight to its exact load state. This statement also
applies to finite state encodings, once their predecessor operation is verified. -/
theorem exactTable_sound {α σ : Type*} [DecidableEq σ] (weight : α → ℕ)
    (previous : α → σ → Option σ) (load : List α → σ)
    (store : (σ → ℕ) → σ → ℕ) (hstore : ∀ f s, store f s = f s)
    {items selected : List α} (hsel : selected.Sublist items)
    (hprev : ∀ i xs, (i :: xs).Sublist items → previous i (load (i :: xs)) = some (load xs)) :
    (selected.map weight).sum + 1 ≤ exactTable weight previous (load []) store items (load selected) := by
  induction hsel with
  | slnil => simp [exactTable]
  | @cons xs ys i h ih =>
    apply le_trans (ih (fun a l hl ↦ hprev a l (hl.cons i)))
    simp only [exactTable, List.foldr_cons, hstore]
    exact Nat.le_max_left ..
  | @cons_cons xs ys i h ih =>
    have hrec := ih (fun a l hl ↦ hprev a l (hl.cons i))
    have hp := hprev i xs (h.cons_cons i)
    simp only [List.map_cons, List.sum_cons, exactTable, List.foldr_cons, hstore, exactStep, hp]
    apply le_trans _ (Nat.le_max_right ..)
    change weight i + (xs.map weight).sum + 1 ≤
      if exactTable weight previous (load []) store ys (load xs) = 0 then 0
      else weight i + exactTable weight previous (load []) store ys (load xs)
    split <;> omega

/-- Counts of memberships in each chosen tight set. -/
def loads {α β : Type*} (hit : α → β → Bool) (selected : List α) (j : β) : ℕ :=
  selected.countP fun i ↦ hit i j

/-- Remove one selected item from a tuple of exact hit counts if all touched
coordinates are positive. -/
def unhit {α β : Type*} [Fintype β] (hit : α → β → Bool) (i : α) (s : β → ℕ) :
    Option (β → ℕ) :=
  if ∀ j, hit i j = true → 0 < s j then
    some fun j ↦ if hit i j then s j - 1 else s j
  else none

theorem unhit_loads {α β : Type*} [Fintype β] (hit : α → β → Bool) (i : α) (xs : List α) :
    unhit hit i (loads hit (i :: xs)) = some (loads hit xs) := by
  have h : ∀ j, hit i j = true → 0 < loads hit (i :: xs) j := by
    intro j hj
    simp [loads, hj]
  rw [unhit, ite_eq_left h]
  congr 1
  funext j
  cases hj : hit i j <;> simp [loads, hj]

def memoCoordinate {α : Type*} (width : ℕ) (f : ℕ → α) : ℕ → α :=
  let a := Array.ofFn (fun (i : Fin width) ↦ f i)
  fun i ↦ if h : i < width then a[i]'(by simpa [a] using h) else f i

theorem memoCoordinate_apply {α : Type*} (width : ℕ) (f : ℕ → α) (i : ℕ) :
    memoCoordinate width f i = f i := by
  unfold memoCoordinate
  split <;> simp

/-- Materialize all coordinates from zero through their capacities. Values outside
this box are computed directly, so this operation preserves the function everywhere. -/
def storeLoads {α : Type*} : {k : ℕ} → (Fin k → ℕ) →
    ((Fin k → ℕ) → α) → (Fin k → ℕ) → α
  | 0, _, f => f
  | _ + 1, caps, f =>
    let table := memoCoordinate (caps 0 + 1) fun a ↦
      storeLoads (Fin.tail caps) (fun tail ↦ f (Fin.cons a tail))
    fun s ↦ table (s 0) (Fin.tail s)

theorem storeLoads_apply {α : Type*} {k : ℕ} (caps : Fin k → ℕ)
    (f : (Fin k → ℕ) → α) (s : Fin k → ℕ) : storeLoads caps f s = f s := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [storeLoads, memoCoordinate_apply, ih, Fin.cons_self_tail]

/-- The numerical check at an exact leaf bounds every sublist saturating its chosen
tight capacities. -/
theorem weight_le_of_exact {α β : Type*} [Fintype β] (weight : α → ℕ) (hit : α → β → Bool)
    (store : ((β → ℕ) → ℕ) → (β → ℕ) → ℕ) (hstore : ∀ f s, store f s = f s)
    {items selected : List α} (hsel : selected.Sublist items) (cap : β → ℕ)
    (hsat : loads hit selected = cap) (allowance : ℕ)
    (hcert : exactTable weight (unhit hit) (loads hit []) store items cap ≤ allowance + 1) :
    (selected.map weight).sum ≤ allowance := by
  have h := exactTable_sound weight (unhit hit) (loads hit) store hstore hsel
    (fun i xs _ ↦ unhit_loads hit i xs)
  rw [hsat] at h
  omega

/-- Transfer a sublist packing bound to the unordered family of graph supports. -/
theorem finset_weight_le_of_sublists {α β : Type*} [DecidableEq α] (weight : α → ℕ)
    (hit : α → β → Bool) {items : List α} (hnodup : items.Nodup)
    {selected : Finset α} (hsub : selected ⊆ items.toFinset) (cap : β → ℕ)
    (hsat : ∀ j, hitCount selected hit j = cap j) (allowance : ℕ)
    (bound : ∀ P : List α, P.Sublist items → loads hit P = cap →
      (P.map weight).sum ≤ allowance) : ∑ i ∈ selected, weight i ≤ allowance := by
  let P := items.filter fun i ↦ decide (i ∈ selected)
  have hP : P.toFinset = selected := by
    ext i
    simp only [P, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hi ↦ ⟨List.mem_toFinset.mp (hsub hi), hi⟩⟩
  have hnd : P.Nodup := hnodup.filter _
  have hload : loads hit P = cap := by
    funext j
    rw [← hsat j, ← hP]
    unfold loads hitCount
    rw [List.countP_eq_length_filter, ← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter _)]
  rw [← hP, List.sum_toFinset weight hnd]
  exact bound P List.filter_sublist hload

/-- A tree over possible tight supports. Its first split can choose any candidate and
sets the maximum cardinality. Later splits choose a candidate containing the pivot. -/
inductive CoverTree {V : Type*} [DecidableEq V] (candidates : Finset (Finset V))
    (leaf : Finset (Finset V) → Finset V → ℕ → Prop) :
    Finset (Finset V) → Finset V → ℕ → Prop
  | done {chosen uncovered largest} (valid : leaf chosen uncovered largest) :
      CoverTree candidates leaf chosen uncovered largest
  | branch {chosen uncovered largest} (pivot : V) (pivot_mem : pivot ∈ uncovered)
      (children : ∀ j ∈ candidates, j.card ≤ largest → (chosen = ∅ ∨ pivot ∈ j) →
        CoverTree candidates leaf (insert j chosen) (uncovered \ j)
          (if chosen = ∅ then j.card else largest)) :
      CoverTree candidates leaf chosen uncovered largest

/-- An actual family of tight supports follows a branch to a valid leaf. On the
first split use a largest tight support. On later splits use any tight support which
contains the pivot. -/
theorem CoverTree.sound {V : Type*} [DecidableEq V] {candidates tight : Finset (Finset V)}
    {leaf : Finset (Finset V) → Finset V → ℕ → Prop} {goal : Prop}
    (hcand : tight ⊆ candidates)
    (finish : ∀ chosen uncovered largest, leaf chosen uncovered largest → chosen ⊆ tight →
      (∀ v ∈ uncovered, ∃ j ∈ tight, v ∈ j) → (∀ j ∈ tight, j.card ≤ largest) → goal)
    {chosen uncovered largest} (tree : CoverTree candidates leaf chosen uncovered largest)
    (hchosen : chosen ⊆ tight) (hcover : ∀ v ∈ uncovered, ∃ j ∈ tight, v ∈ j)
    (hsize : ∀ j ∈ tight, j.card ≤ largest) : goal := by
  induction tree with
  | done valid => exact finish _ _ _ valid hchosen hcover hsize
  | @branch chosen uncovered largest v hv children ih =>
    obtain ⟨w, hw, hvw⟩ := hcover v hv
    by_cases he : chosen = ∅
    · obtain ⟨j, hj, hmax⟩ := tight.exists_max_image Finset.card ⟨w, hw⟩
      apply ih j (hcand hj) (hsize j hj) (Or.inl he)
      · exact Finset.insert_subset hj hchosen
      · exact fun u hu ↦ hcover u (Finset.mem_sdiff.mp hu).1
      · simpa [he] using hmax
    · apply ih w (hcand hw) (hsize w hw) (Or.inr hvw)
      · exact Finset.insert_subset hw hchosen
      · exact fun u hu ↦ hcover u (Finset.mem_sdiff.mp hu).1
      · simpa [he] using hsize

end Erdos1011.Packing
