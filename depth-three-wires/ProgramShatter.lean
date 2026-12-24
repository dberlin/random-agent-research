module
public import Mathlib

@[expose] public section

namespace DepthThree

open Finset Classical

/-- Every full alphabet pattern agrees on `S` with some member of `Λ`. -/
def ShattersQ {K : ℕ} {A : Type*} (Λ : Finset (Fin K → A)) (S : Finset (Fin K)) : Prop :=
  ∀ pat : Fin K → A, ∃ v ∈ Λ, ∀ i ∈ S, v i = pat i

/-- Weighted Sauer–Pajor bound for full shattering over a finite alphabet. -/
theorem card_le_weighted_shattered {K : ℕ} {A : Type*} [Fintype A]
    (Λ : Finset (Fin K → A)) (hq : 2 ≤ Fintype.card A) :
    Λ.card ≤ ∑ S ∈ univ.filter (ShattersQ Λ), (Fintype.card A - 1) ^ (K - S.card) := by
  induction K with
  | zero =>
    rcases Λ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact Nat.zero_le _
    have h : ShattersQ Λ ∅ := fun _ => ⟨v, hv, by simp⟩
    calc
      Λ.card ≤ 1 := by simpa using card_le_univ Λ
      _ = ∑ S ∈ ({∅} : Finset (Finset (Fin 0))), (Fintype.card A - 1) ^ (0 - S.card) := by simp
      _ ≤ _ := sum_le_sum_of_subset (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, h⟩))
  | succ K ih =>
    -- The prefixes in the union and intersection of the last-letter slices.
    let F (v : Fin K → A) := univ.filter fun a : A => Fin.snoc v a ∈ Λ
    let U := univ.filter fun v => (F v).Nonempty
    let I := univ.filter fun v => F v = univ
    have hsplit : Λ.card ≤ (Fintype.card A - 1) * U.card + I.card := by
      calc
        Λ.card = ∑ w : Fin (K + 1) → A, if w ∈ Λ then 1 else 0 := by
          rw [← card_filter]; simp
        _ = ∑ v, (F v).card := by
          rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (K + 1) => A)),
            Fintype.sum_prod_type_right]
          simp only [F, card_filter, Fin.snocEquiv_apply]
          congr!
        _ ≤ ∑ v, ((if (F v).Nonempty then Fintype.card A - 1 else 0) +
            (if F v = univ then 1 else 0)) := by
          refine sum_le_sum fun v _ => ?_
          rcases (F v).eq_empty_or_nonempty with he | hn
          · rw [he, card_empty]; exact Nat.zero_le _
          rw [ite_eq_left hn]
          split
          · have := card_le_univ (F v); omega
          · rename_i h
            have := (F v).card_lt_iff_ne_univ.mpr h
            omega
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter, ← card_filter, sum_const, smul_eq_mul, mul_comm]
    let lift (S : Finset (Fin K)) := S.map Fin.castSuccEmb
    have fresh (S : Finset (Fin K)) : Fin.last K ∉ lift S := by
      simp [lift, Fin.castSucc_ne_last]
    have hinj : Function.Injective lift := map_injective _
    have hcard (S : Finset (Fin K)) : (lift S).card = S.card := card_map Fin.castSuccEmb
    refine hsplit.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ (ih U)) (ih I)).trans ?_)
    rw [mul_sum, ← sum_filter_not_add_sum_filter (univ.filter (ShattersQ Λ))
      (fun S => Fin.last K ∈ S)]
    apply Nat.add_le_add
    · -- A union witness supplies some last letter; the new site is not prescribed.
      refine sum_le_sum_of_injOn lift hinj.injOn ?_ ?_ (fun _ _ _ => Nat.zero_le _)
      · rintro _ hT
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, fresh S⟩
        intro pat
        obtain ⟨v, hv, hagree⟩ := (mem_filter.mp hS).2 (Fin.init pat)
        obtain ⟨a, ha⟩ := (mem_filter.mp hv).2
        refine ⟨Fin.snoc v a, (mem_filter.mp ha).2, fun i hi => ?_⟩
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        rw [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
        exact hagree j hj
      · intro S _
        have hS : S.card ≤ K := by simpa using card_le_univ S
        apply le_of_eq
        rw [hcard, show K + 1 - S.card = K - S.card + 1 by omega, pow_succ']
    · -- An intersection witness allows the requested last letter as well.
      have hins : Function.Injective (fun S => insert (Fin.last K) (lift S)) :=
        fun S T h => hinj (insert_injOn_notMem _ (fresh S) (fresh T) h)
      refine sum_le_sum_of_injOn _ hins.injOn ?_ ?_ (fun _ _ _ => Nat.zero_le _)
      · rintro _ hT
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_insert_self ..⟩
        intro pat
        obtain ⟨v, hv, hagree⟩ := (mem_filter.mp hS).2 (Fin.init pat)
        have ha : pat (Fin.last K) ∈ F v := by rw [(mem_filter.mp hv).2]; exact mem_univ _
        refine ⟨Fin.snoc v (pat (Fin.last K)), (mem_filter.mp ha).2, fun i hi => ?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact Fin.snoc_last ..
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        rw [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
        exact hagree j hj
      · intro S _
        apply le_of_eq
        rw [card_insert_of_notMem (fresh S), hcard, Nat.succ_sub_succ_eq_sub]

end DepthThree

#print axioms DepthThree.card_le_weighted_shattered
