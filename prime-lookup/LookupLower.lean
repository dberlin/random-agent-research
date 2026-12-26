module

public import LookupSupport
public import LookupGates

@[expose] public section

namespace PrimeLookup

open Finset
open scoped Classical

noncomputable section

/-- Lemma 4, lower layers. Only gates receiving a live occurrence need a
restricted truth table in the joint code. All other outputs are constants
on the row, including gates with no pins. -/
theorem lowerRows {U G : Type} {J : G → Type} [Fintype G] [∀ g, Fintype (J g)]
    {q : ℕ} (hq : 1 ≤ q) (L : Finset (Σ g, J g))
    (bot : (U → Bool) → U → (Σ g, J g) → Bool) (known : (↥L → Bool) → U → ↥L → Bool)
    (hbot : ∀ y, ∃ (h : ↥L → Bool) (c : (Σ g, J g) → Bool), ∀ u e,
      bot y u e = if he : e ∈ L then known h u ⟨e, he⟩ else c e)
    (F : ∀ g, (J g → Bool) → Bool) (hF : ∀ g, GateBudget q (F g)) :
    ∃ (α β K : Type) (_ : Fintype α) (_ : Fintype β) (_ : Fintype K)
      (proj : G → α ⊕ β) (decode : K → U → α → Bool),
      Fintype.card α ≤ L.card ∧ Fintype.card K ≤ 2 ^ L.card * q ^ L.card ∧
      ∀ y, ∃ (k : K) (w : β → Bool), ∀ u g,
        F g (fun j => bot y u ⟨g, j⟩) = Sum.elim (decode k u) w (proj g) := by
  let S (g : G) := univ.filter fun j : J g => (⟨g, j⟩ : Σ g, J g) ∈ L
  let α := {g : G // (S g).Nonempty}
  let β := {g : G // ¬ (S g).Nonempty}
  let proj (g : G) : α ⊕ β :=
    if hg : (S g).Nonempty then .inl ⟨g, hg⟩ else .inr ⟨g, hg⟩
  -- The live pins of distinct active gates are disjoint occurrences.
  let pin (t : Σ a : α, ↥(S a.val)) : ↥L :=
    ⟨⟨t.1.val, t.2.val⟩, (mem_filter.mp t.2.property).2⟩
  have hinj : Function.Injective pin := by
    rintro ⟨⟨g, hg⟩, ⟨j, hj⟩⟩ ⟨⟨g', hg'⟩, ⟨j', hj'⟩⟩ h
    have he : (⟨g, j⟩ : Σ g, J g) = ⟨g', j'⟩ := congrArg Subtype.val h
    cases he
    rfl
  have hsum : (∑ a : α, (S a.val).card) ≤ L.card := by
    simpa only [Fintype.card_sigma, Fintype.card_coe] using Fintype.card_le_of_injective pin hinj
  let restrict (g : G) (c x : J g → Bool) := F g (fun j => if j ∈ S g then x j else c j)
  let R (a : α) := univ.image (restrict a.val)
  let K := (↥L → Bool) × (∀ a : α, ↥(R a))
  let decode (k : K) (u : U) (a : α) := (k.2 a).val fun j =>
    if he : (⟨a.val, j⟩ : Σ g, J g) ∈ L then known k.1 u ⟨_, he⟩ else false
  refine ⟨α, β, K, inferInstance, inferInstance, inferInstance, proj, decode, ?_, ?_, ?_⟩
  · refine le_trans ?_ hsum
    simpa using (sum_le_sum (s := univ) (fun a _ =>
      show 1 ≤ (S (a : α).val).card from card_pos.mpr a.property))
  · unfold K
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_pi]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ ∏ a : α, q ^ (S a.val).card := by
        apply prod_le_prod
        intro a _
        rw [Fintype.card_coe]
        exact hF a.val (S a.val) a.property
      _ ≤ q ^ L.card := by rw [prod_pow_eq_pow_sum]; exact Nat.pow_le_pow_right hq hsum
  intro y
  obtain ⟨h, c, hc⟩ := hbot y
  let C (g : G) (j : J g) := c ⟨g, j⟩
  let r (a : α) : ↥(R a) := ⟨restrict a.val (C a.val), mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨(h, r), fun b => F b.val (C b.val), ?_⟩
  intro u g
  by_cases hg : (S g).Nonempty
  · simp only [proj, dite_eq_left hg, Sum.elim_inl, decode, r, restrict]
    apply congrArg (F g)
    funext j
    rw [hc]
    by_cases hj : (⟨g, j⟩ : Σ g, J g) ∈ L <;> simp [S, hj, C]
  · simp only [proj, dite_eq_right hg, Sum.elim_inr]
    apply congrArg (F g)
    funext j
    have hj : (⟨g, j⟩ : Σ g, J g) ∉ L := fun hmem => hg ⟨j, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
    rw [hc, dite_eq_right hj]

end

end PrimeLookup
