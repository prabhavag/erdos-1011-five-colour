module

public import R5Kernel.Probes.S11C5CanonicalDefinitions

/-!
# Independent sets in a cycle with isolated vertices

The successor of every chosen cycle vertex lies outside an independent set. Rotation
is injective, so at most half of the cycle vertices belong to the set.
-/

@[expose] public section

namespace Erdos1011.Extension

/-- An independent set omits at least half of the cycle, rounded upwards. -/
theorem cycle_independent {s ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓs : ℓ ≤ s)
    {J : Finset (Fin s)} (ind : (cycleGraph s ℓ).IsIndepSet (J : Set (Fin s))) :
    J.card ≤ s - (ℓ + 1) / 2 := by
  classical
  let : NeZero ℓ := ⟨by omega⟩
  let inc := Fin.castLEEmb hℓs
  let C := Finset.univ.map inc
  let K := Finset.univ.filter (fun x : Fin ℓ => inc x ∈ J)
  let rotate := (Equiv.addRight (1 : Fin ℓ)).toEmbedding
  have rotatesOutside : K.map rotate ⊆ Kᶜ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    apply Finset.mem_compl.mpr
    intro hy
    have hxJ := (Finset.mem_filter.mp hx).2
    have hyJ := (Finset.mem_filter.mp hy).2
    have one : (1 : Fin ℓ).val = 1 := Nat.mod_eq_of_lt (show (1 : ℕ) < ℓ by omega)
    have next : (rotate x).val = (x.val + 1) % ℓ := by
      change ((x + 1 : Fin ℓ)).val = _
      rw [Fin.val_add, one]
    have ne : inc x ≠ inc (rotate x) := by
      intro eq
      have h := congrArg Fin.val (inc.injective eq)
      rw [next] at h
      by_cases small : x.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt small] at h
        omega
      · rw [show x.val + 1 = ℓ by omega, Nat.mod_self] at h
        omega
    apply ind hxJ hyJ ne
    change inc x ≠ inc (rotate x) ∧ (cycleRel s ℓ (inc x) (inc (rotate x)) ∨ _)
    exact ⟨ne, Or.inl ⟨x.isLt, (rotate x).isLt, Or.inl next.symm⟩⟩
  have half := Finset.card_le_card rotatesOutside
  rw [Finset.card_map, Finset.card_compl, Fintype.card_fin] at half
  have hmap : K.map inc = J ∩ C := by
    ext x
    simp only [K, C, Finset.mem_map, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i, rfl⟩
    · rintro ⟨hi, i, rfl⟩
      exact ⟨i, hi, rfl⟩
  have outside : J \ C ⊆ Cᶜ := fun _ hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have count := Finset.card_le_card outside
  have cardC : C.card = ℓ := by simp [C]
  rw [Finset.card_compl, Fintype.card_fin, cardC] at count
  have split := Finset.card_sdiff_add_card_inter J C
  rw [← hmap, Finset.card_map] at split
  omega

/-- An independent support in an odd cycle with isolated vertices omits at least
$\lceil\ell/2\rceil$ of the $s$ vertices. -/
theorem cycle_support_card_le {s ℓ : ℕ} (_hs : 8 ≤ s) (_ht : s ≤ 11) (hℓ : 5 ≤ ℓ)
    (hℓs : ℓ ≤ s) (_odd : Odd ℓ) {J : Finset (Fin s)} (hJ : J ∈ cycleTypes s ℓ) :
    J.card ≤ s - (ℓ + 1) / 2 :=
  cycle_independent (by omega) hℓs (Finset.mem_filter.mp hJ).2.2

end Erdos1011.Extension
