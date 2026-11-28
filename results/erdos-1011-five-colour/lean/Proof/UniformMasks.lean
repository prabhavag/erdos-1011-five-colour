module

public import UniformPacking
public import PackingMasks
public import UniformRows

/-! A numerical checker for uniform prices on any labelled residual cycle. -/

@[expose] public section

namespace Erdos1011.Packing.Uniform

private noncomputable def encode (s : ℕ) : Finset (Fin s) ↪ ℕ :=
  (Mask.equiv s).toEmbedding.trans Fin.valEmbedding

private theorem encode_and {s : ℕ} (I J : Finset (Fin s)) :
    encode s I &&& encode s J = encode s (I ∩ J) := by
  let m : Mask.Code s := ⟨encode s I &&& encode s J, Nat.and_lt_two_pow _ (Mask.equiv s J).isLt⟩
  have hm : Mask.decode m = I ∩ J := by
    rw [← Mask.decode_equiv I, ← Mask.decode_equiv J]
    ext v
    simp only [Mask.mem_decode, Finset.mem_inter, m, encode, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Fin.valEmbedding_apply, Nat.testBit_and, Bool.and_eq_true]
  exact congrArg Fin.val ((Mask.equiv_decode m).symm.trans (congrArg (Mask.equiv s) hm))

private theorem encode_outside {s : ℕ} (R J : Finset (Fin s)) :
    outside (encode s R) (encode s J) = encode s (R \ J) := by
  let m : Mask.Code s := ⟨outside (encode s R) (encode s J), Nat.xor_lt_two_pow
    (Mask.equiv s R).isLt (Nat.and_lt_two_pow _ (Mask.equiv s J).isLt)⟩
  have hm : Mask.decode m = R \ J := by
    rw [← Mask.decode_equiv R, ← Mask.decode_equiv J]
    ext v
    simp only [Mask.mem_decode, Finset.mem_sdiff, m, outside, encode, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Fin.valEmbedding_apply, Nat.testBit_xor, Nat.testBit_and]
    cases (Mask.equiv s R).val.testBit v.val <;> cases (Mask.equiv s J).val.testBit v.val <;> decide
  exact congrArg Fin.val ((Mask.equiv_decode m).symm.trans (congrArg (Mask.equiv s) hm))

private theorem encode_disjoint {s : ℕ} (I J : Finset (Fin s)) :
    encode s I &&& encode s J = 0 ↔ Disjoint I J := by
  have h := Mask.hits_equiv I J
  simp [Mask.hits] at h
  simpa [encode] using not_congr h

/-- One checked union supplies the two prices for every contained independent support. -/
theorem values_of_check {s ℓ q : ℕ} (u : List ℕ) (w : ℕ → ℕ)
    (prices : ℕ → ℕ → ℕ × ℕ) (hnodup : u.Nodup) (hsize : ∀ i ∈ u, i < 2 ^ s)
    (hu : ∀ i : Mask.Code s, i.val ∈ u ↔ Mask.decode i ∈ cycleTypes s ℓ)
    (hw : ∀ i : Mask.Code s, w i.val = Mask.weight s i)
    (m : Mask.Code s) (hc : check u w prices q m.val = true)
    {J : Finset (Fin s)} (hJ : J ∈ cycleTypes s ℓ) (hJR : J ⊆ Mask.decode m) :
    ∃ a b, value (cycleTypes s ℓ) (Mask.decode m) J a b < 2 * (q + 1) := by
  let R := Mask.decode m
  have hweight (I : Finset (Fin s)) : w (encode s I) = I.card :=
    (hw _).trans (Mask.weight_equiv I)
  have heq : u.toFinset = (cycleTypes s ℓ).map (encode s) := by
    ext i
    constructor
    · intro hi
      have hui := List.mem_toFinset.mp hi
      let m : Mask.Code s := ⟨i, hsize i hui⟩
      exact Finset.mem_map.mpr ⟨Mask.decode m, (hu m).1 hui,
        congrArg Fin.val (Mask.equiv_decode m)⟩
    · intro hi
      obtain ⟨I, hI, rfl⟩ := Finset.mem_map.mp hi
      exact List.mem_toFinset.mpr ((hu _).2 (by simpa using hI))
  let r := encode s R
  let j := encode s J
  let p := prices (w r) (w j)
  refine ⟨p.1, p.2, ?_⟩
  have hj : j ∈ u := (hu _).2 (by simpa using hJ)
  have hmask : j &&& r = j := (encode_and J R).trans (congrArg (encode s) (Finset.inter_eq_left.mpr hJR))
  have hr : r = m.val := congrArg Fin.val (Mask.equiv_decode m)
  rw [← hr] at hc
  have hv := List.all_eq_true.mp hc j hj
  change ((j &&& r != j) || decide (row u w r j p.1 p.2 < 2 * (q + 1))) = true at hv
  simp [hmask] at hv
  rw [row, ← List.sum_toFinset _ hnodup, heq, Finset.sum_map] at hv
  simp only [residue, r, j, encode_disjoint] at hv
  simpa only [value, excess, encode_outside, encode_and, hweight] using hv

theorem supportSurplus_le_of_rows {s ℓ q : ℕ} (u : List ℕ) (w : ℕ → ℕ)
    (prices : ℕ → ℕ → ℕ × ℕ) (hnodup : u.Nodup) (hsize : ∀ i ∈ u, i < 2 ^ s)
    (hu : ∀ i : Mask.Code s, i.val ∈ u ↔ Mask.decode i ∈ cycleTypes s ℓ)
    (hw : ∀ i : Mask.Code s, w i.val = Mask.weight s i)
    (hc : ∀ r : Mask.Code s, check u w prices q r.val = true)
    {A B : Finset (Finset (Fin s))} (hA : A ⊆ cycleTypes s ℓ) (hB : B ⊆ cycleTypes s ℓ)
    (hcompat : DegreeCompatible A B) : supportSurplus A B ≤ q := by
  apply supportSurplus_le_of_values hA hB hcompat
  intro R J hJ hJR
  simpa only [Mask.decode_equiv] using
    (values_of_check u w prices hnodup hsize hu hw (Mask.equiv s R)
      (hc _) hJ (by simpa only [Mask.decode_equiv] using hJR))

end Erdos1011.Packing.Uniform
