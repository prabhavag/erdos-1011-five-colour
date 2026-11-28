module

public import R5Kernel.Parts.M006
public import R5Kernel.Probes.S11C5CanonicalDefinitions
public import Packing

/-!
# Binary encoding for the support-packing certificate

Bit $i$ records membership of vertex $i$ in a support. The encoding preserves
the support weights and intersection counts used in the extremal reduction.
-/

@[expose] public section

namespace Erdos1011.Packing.Mask

abbrev Code (s : ℕ) := Fin (2 ^ s)

def decode {s : ℕ} (m : Code s) : Finset (Fin s) :=
  Finset.univ.filter fun i => m.val.testBit i.val

@[simp] theorem mem_decode {s : ℕ} {m : Code s} {i : Fin s} :
    i ∈ decode m ↔ m.val.testBit i.val = true := by simp [decode]

theorem decode_injective (s : ℕ) : Function.Injective (decode (s := s)) := by
  intro m n h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < s
  · have hmem : (⟨i, hi⟩ : Fin s) ∈ decode m ↔ (⟨i, hi⟩ : Fin s) ∈ decode n := by rw [h]
    simpa using hmem
  · have hpow := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (m.isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (n.isLt.trans_le hpow)]

/-- The canonical equivalence between supports and bounded bit masks. -/
noncomputable def equiv (s : ℕ) : Finset (Fin s) ≃ Code s :=
  (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨decode_injective s, by simp [Code]⟩)).symm

@[simp] theorem decode_equiv {s : ℕ} (I : Finset (Fin s)) : decode (equiv s I) = I :=
  (equiv s).symm_apply_apply I

@[simp] theorem equiv_decode {s : ℕ} (i : Code s) : equiv s (decode i) = i :=
  (equiv s).apply_symm_apply i

def weight (s : ℕ) (m : Code s) : ℕ := (List.range s).countP m.val.testBit

theorem weight_eq_card_decode {s : ℕ} (m : Code s) : weight s m = (decode m).card := by
  have e : ((List.range s).filter m.val.testBit).toFinset = (decode m).map Fin.valEmbedding := by
    ext i
    simp [decode]
    constructor
    · rintro ⟨hi, hb⟩
      exact ⟨⟨i, hi⟩, hb, rfl⟩
    · rintro ⟨k, h, rfl⟩
      exact ⟨k.isLt, h⟩
  rw [weight, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _), e, Finset.card_map]

@[simp] theorem weight_equiv {s : ℕ} (I : Finset (Fin s)) : weight s (equiv s I) = I.card := by
  rw [weight_eq_card_decode, decode_equiv]

def hits {s : ℕ} (i j : Code s) : Bool := (i.val &&& j.val) != 0

private theorem decode_empty_iff {s : ℕ} (m : Code s) : decode m = ∅ ↔ m.val = 0 := by
  let z : Code s := ⟨0, Nat.two_pow_pos s⟩
  have hz : decode z = ∅ := by ext; simp [z]
  constructor
  · intro h
    exact congrArg Fin.val (decode_injective s (h.trans hz.symm))
  · intro h
    rw [show m = z from Fin.ext h, hz]

theorem hits_iff {s : ℕ} (i j : Code s) : hits i j ↔ ¬ Disjoint (decode i) (decode j) := by
  let k : Code s := ⟨i.val &&& j.val, Nat.and_lt_two_pow _ j.isLt⟩
  have hk : decode k = decode i ∩ decode j := by ext; simp [k]
  rw [Finset.disjoint_iff_inter_eq_empty, ← hk, decode_empty_iff]
  simp [hits, k]

@[simp] theorem hits_equiv {s : ℕ} (I J : Finset (Fin s)) :
    hits (equiv s I) (equiv s J) ↔ ¬ Disjoint I J := by rw [hits_iff]; simp

noncomputable def family {s : ℕ} (P : Finset (Finset (Fin s))) : Finset (Code s) :=
  P.map (equiv s).toEmbedding

@[simp] theorem supportWeight_family {s : ℕ} (P : Finset (Finset (Fin s))) :
    (∑ i ∈ family P, weight s i) = supportWeight P := by simp [family, supportWeight]

@[simp] theorem supportHits_family {s : ℕ} (P : Finset (Finset (Fin s))) (J : Finset (Fin s)) :
    hitCount (family P) hits (equiv s J) = supportHits P J := by
  simp only [hitCount, Finset.card_filter, family, Finset.sum_map, Function.Embedding.coeFn_mk,
    hits_equiv, supportHits]
  apply Finset.sum_congr rfl
  intro I _
  by_cases h : Disjoint I J <;> simp [h]

theorem degreeCompatible_family {s : ℕ} {A B : Finset (Finset (Fin s))}
    (h : DegreeCompatible A B) :
    (∀ i ∈ family A, weight s i ≤ hitCount (family B) hits i) ∧
    (∀ j ∈ family B, weight s j ≤ hitCount (family A) hits j) := by
  constructor
  · intro i hi
    obtain ⟨I, hI, rfl⟩ := Finset.mem_map.mp hi
    simpa using h.1 I hI
  · intro j hj
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_map.mp hj
    simpa using h.2 J hJ

def c9Candidates : Finset (Code 9) :=
  Finset.univ.filter fun m => m.val ≠ 0 ∧
    ∀ i : Fin 9, !(m.val.testBit i.val && m.val.testBit ((i.val + 1) % 9))

theorem mem_c9Candidates_iff (m : Code 9) : m ∈ c9Candidates ↔ decode m ∈ cycleTypes 9 9 := by
  simp only [c9Candidates, cycleTypes, Finset.mem_filter, Finset.mem_univ, true_and]
  revert m
  decide +kernel

theorem family_subset_c9 {A : Finset (Finset (Fin 9))} (h : A ⊆ cycleTypes 9 9) :
    family A ⊆ c9Candidates := by
  intro m hm
  obtain ⟨I, hI, rfl⟩ := Finset.mem_map.mp hm
  exact (mem_c9Candidates_iff _).2 (by simpa using h hI)

end Erdos1011.Packing.Mask
