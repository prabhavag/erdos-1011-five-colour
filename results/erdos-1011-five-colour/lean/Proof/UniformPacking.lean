module

public import PackingSurplus

/-! Two uniform prices for a largest tight support and the remaining vertices of
the tight union in a minimal support family. -/

@[expose] public section

namespace Erdos1011.Packing.Uniform

def excess {s : ℕ} (R J I : Finset (Fin s)) (a b : ℕ) : ℕ :=
  if Disjoint I R then 0 else
    2 * I.card - (a * (I ∩ (R \ J)).card + if Disjoint I J then 0 else b)

def value {s : ℕ} (U : Finset (Finset (Fin s))) (R J : Finset (Fin s)) (a b : ℕ) : ℕ :=
  J.card * (b + a * (R \ J).card) + ∑ I ∈ U, excess R J I a b

private def constraints {s : ℕ} (R J : Finset (Fin s)) : Finset (Option (Fin s)) :=
  insert none ((R \ J).map Function.Embedding.some)

private def hit {s : ℕ} (J I : Finset (Fin s)) : Option (Fin s) → Bool
  | none => decide (¬Disjoint I J)
  | some e => decide (e ∈ I)

private def price {s : ℕ} (a b : ℕ) : Option (Fin s) → ℕ
  | none => b
  | some _ => a

private theorem charge_eq {s : ℕ} (R J I : Finset (Fin s)) (a b : ℕ) :
    charge (constraints R J) (hit J) (price a b) I =
      a * (I ∩ (R \ J)).card + if Disjoint I J then 0 else b := by
  unfold charge constraints
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  simp [hit, price, Nat.mul_comm, Finset.inter_comm, Nat.add_comm]

theorem supportSurplus_le_of_values {s q : ℕ} {A B U : Finset (Finset (Fin s))}
    (hA : A ⊆ U) (hB : B ⊆ U) (hcompat : DegreeCompatible A B)
    (cert : ∀ R J : Finset (Fin s), J ∈ U → J ⊆ R →
      ∃ a b, value U R J a b < 2 * (q + 1)) : supportSurplus A B ≤ q := by
  obtain ⟨P, hP, hdom, hmin⟩ := exists_support_minimal_representative hcompat.2
  have hsurp := supportSurplus_le_weight_sub_slack hcompat hP hdom
  suffices hw : supportWeight P ≤ q by omega
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp [supportWeight]
  let R := supportTightUnion P B
  let T := supportTightMembers P B
  obtain ⟨I, hI⟩ := hne
  obtain ⟨K, hKB, hK, _⟩ := hmin I hI
  have hT : T.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨hKB, hK⟩⟩
  obtain ⟨J, hJ, hmax⟩ := T.exists_max_image Finset.card hT
  obtain ⟨hJB, ht⟩ := Finset.mem_filter.mp hJ
  have hJR : J ⊆ R := fun v hv => mem_supportTightUnion_iff.mpr ⟨J, hJB, ht, hv⟩
  obtain ⟨a, b, hv⟩ := cert R J (hB hJB) hJR
  have hcap : ∀ x ∈ constraints R J, hitCount P (hit J) x ≤ J.card := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hsing
    · exact (hitCount_eq_supportHits P J).trans ht |>.le
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hsing
      obtain ⟨L, hLB, hL, hvL⟩ := mem_supportTightUnion_iff.mp (Finset.mem_sdiff.mp hv).1
      have hc := singleton_capacity (P := P) (B := B)
        ⟨L, Finset.mem_filter.mpr ⟨hLB, hL⟩, hvL⟩ (fun M hM _ => hmax M hM)
      simpa [hitCount, hit] using hc
  apply weight_le_of_price Finset.card (hit J) (fun _ => J.card) (price a b) q
    (subset_items_meeting_tight_union (hP.trans hA) hmin) hcap
  have hcost : (∑ x ∈ constraints R J, J.card * price a b x) =
      J.card * (b + a * (R \ J).card) := by
    simp [constraints, price]
    ring
  simpa only [hcost, Finset.sum_filter,
    charge_eq, value, excess, ite_not] using hv

end Erdos1011.Packing.Uniform
