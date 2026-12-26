module

public import Mathlib

@[expose] public section

namespace AffineMemory

open Finset

/-! Checks are indexed, so equal intervals may occur with arbitrary multiplicity.
The counting argument does not need the interval property. -/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def load (I : α → Finset β) (A : Finset α) (x : β) : ℕ :=
  (A.filter fun a => x ∈ I a).card

def hits (I : α → Finset β) (S : Finset α) (J : Finset β) : ℕ :=
  (S.filter fun a => (J ∩ I a).Nonempty).card

def Feasible (I : α → Finset β) (w : β → ℕ) (A : Finset α) : Prop :=
  ∀ x, load I A x ≤ w x

/-- `S` indexes all checks, `A` the accepted checks, and `C` the available cuts. -/
structure CutCertificate (I : α → Finset β) (w : β → ℕ) (S A : Finset α)
    (C J : Finset β) : Prop where
  accepted : A ⊆ S
  feasible : Feasible I w A
  selected : J ⊆ C
  tight : ∀ x ∈ J, load I A x = w x
  cover : ∀ a ∈ S, a ∉ A → (J ∩ I a).Nonempty
  unique : ∀ a ∈ A, ∀ x ∈ J ∩ I a, ∀ y ∈ J ∩ I a, x = y

variable {I : α → Finset β} {w : β → ℕ} {S A : Finset α} {C J : Finset β}

/-- The empty cut set has score zero, so truncating negative scores changes no maximum. -/
def cutPrice (I : α → Finset β) (w : β → ℕ) (S : Finset α) (C : Finset β) : ℕ :=
  C.powerset.sup fun J => hits I S J - ∑ x ∈ J, w x

omit [DecidableEq α] in
private theorem count_filter (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (A.filter p).card = ∑ a ∈ A, if p a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq α] in
theorem sum_load (I : α → Finset β) (A : Finset α) (J : Finset β) :
    ∑ x ∈ J, load I A x = ∑ a ∈ A, (J ∩ I a).card := by
  simp only [load, count_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← count_filter]
  congr 1

private theorem hits_split (h : A ⊆ S) (I : α → Finset β) (J : Finset β) :
    hits I S J = hits I A J + hits I (S \ A) J := by
  unfold hits
  rw [← card_union_of_disjoint (disjoint_sdiff_self_right.mono
    (filter_subset _ _) (filter_subset _ _)), ← filter_union, union_sdiff_of_subset h]

/-- Weak duality: any feasible selection must discard at least this many checks. -/
theorem cutPrice_le (h : A ⊆ S) (hf : Feasible I w A) (C : Finset β) :
    cutPrice I w S C ≤ (S \ A).card := by
  apply Finset.sup_le
  intro J _
  have ha : hits I A J ≤ ∑ x ∈ J, w x := by
    refine le_trans ?_ (Finset.sum_le_sum fun x (_ : x ∈ J) => hf x)
    rw [sum_load, hits, count_filter]
    apply Finset.sum_le_sum
    intro a _
    split
    · exact Finset.card_pos.mpr ‹_›
    · exact Nat.zero_le _
  have hr : hits I (S \ A) J ≤ (S \ A).card := card_filter_le _ _
  rw [hits_split h]
  omega

/-- The selected cuts count the accepted hits without any overcount. -/
theorem CutCertificate.balance (h : CutCertificate I w S A C J) :
    hits I S J = (∑ x ∈ J, w x) + (S \ A).card := by
  rw [hits_split h.accepted, ← Finset.sum_congr rfl h.tight, sum_load]
  congr 1
  · rw [hits, count_filter]
    apply Finset.sum_congr rfl
    intro a ha
    split
    · exact le_antisymm (card_pos.mpr ‹_›) (card_le_one.mpr (h.unique a ha))
    · rename_i hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, card_empty]
  · unfold hits
    rw [filter_true_of_mem]
    intro a ha
    obtain ⟨hs, hn⟩ := mem_sdiff.mp ha
    exact h.cover a hs hn

theorem CutCertificate.rejections_le (h : CutCertificate I w S A C J) :
    (S \ A).card ≤ cutPrice I w S C := by
  have bound : hits I S J - (∑ x ∈ J, w x) ≤ cutPrice I w S C :=
    Finset.le_sup (f := fun K => hits I S K - ∑ x ∈ K, w x) (mem_powerset.mpr h.selected)
  simpa [h.balance] using bound

theorem CutCertificate.exact_price (h : CutCertificate I w S A C J) :
    (S \ A).card = cutPrice I w S C :=
  le_antisymm h.rejections_le (cutPrice_le h.accepted h.feasible C)

section Intervals

variable {γ : Type*} [LinearOrder γ]

/-- Cut interval with inclusive endpoints. Reversed endpoints give the empty interval. -/
def intervals (C : Finset γ) (l r : α → γ) (a : α) : Finset γ :=
  C.filter fun x => l a ≤ x ∧ x ≤ r a

omit [DecidableEq α] in
/-- When the earliest-ending interval is kept, prune all but the rightmost selected
cut inside it. Every later interval hit by a removed cut still meets the survivor. -/
private theorem prune (C : Finset γ) (l r : α → γ) (a : α) (J : Finset γ) :
    ∃ K ⊆ J,
      (∀ x ∈ K ∩ intervals C l r a, ∀ y ∈ K ∩ intervals C l r a, x = y) ∧
      ∀ b, r a ≤ r b → (J ∩ intervals C l r b).Nonempty →
        (K ∩ intervals C l r b).Nonempty := by
  let D := J ∩ intervals C l r a
  by_cases hd : D.Nonempty
  · let z := D.max' hd
    have hz : z ∈ D := max'_mem D hd
    obtain ⟨hj, hi⟩ := mem_inter.mp hz
    obtain ⟨hc, _, hr⟩ := mem_filter.mp hi
    let K := J.filter fun x => x ∈ intervals C l r a → x = z
    refine ⟨K, filter_subset _ _, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨hk, ha⟩ := mem_inter.mp hx
      obtain ⟨hk', ha'⟩ := mem_inter.mp hy
      exact ((mem_filter.mp hk).2 ha).trans ((mem_filter.mp hk').2 ha').symm
    · rintro b hab ⟨x, hx⟩
      obtain ⟨hxj, hxb⟩ := mem_inter.mp hx
      by_cases hxa : x ∈ intervals C l r a
      · have hxz : x ≤ z := le_max' D x (mem_inter.mpr ⟨hxj, hxa⟩)
        exact ⟨z, mem_inter.mpr ⟨mem_filter.mpr ⟨hj, fun _ => rfl⟩,
          mem_filter.mpr ⟨hc, (mem_filter.mp hxb).2.1.trans hxz, hr.trans hab⟩⟩⟩
      · exact ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨hxj, fun h => (hxa h).elim⟩, hxb⟩⟩
  · refine ⟨J, Subset.rfl, ?_, fun _ _ h => h⟩
    exact fun x hx => (hd ⟨x, hx⟩).elim

/-- Greedy packing with residual capacities. On unwinding the recursion a rejection
adds a zero-capacity cut; an acceptance prunes redundant cuts. -/
theorem interval_certificate (S : Finset α) (C : Finset γ) (l r : α → γ) (w : γ → ℕ) :
    ∃ A J, CutCertificate (intervals C l r) w S A C J := by
  let F := intervals C l r
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      exact ⟨∅, ∅, Subset.rfl, by simp [Feasible, load], empty_subset _,
        by simp, by simp, by simp⟩
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image r hS
    have step := ih (S.erase a) (erase_ssubset ha)
    by_cases h : ∃ x ∈ F a, w x = 0
    · obtain ⟨x, hx, hw⟩ := h
      obtain ⟨A, J, cert⟩ := step w
      have hz : load F A x = 0 := Nat.eq_zero_of_le_zero ((cert.feasible x).trans_eq hw)
      refine ⟨A, insert x J, cert.accepted.trans (erase_subset _ _), cert.feasible,
        insert_subset (mem_filter.mp hx).1 cert.selected, ?_, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hz.trans hw.symm
        · exact cert.tight y hy
      · intro b hb hn
        by_cases he : b = a
        · subst b
          exact ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hx⟩⟩
        · obtain ⟨y, hy⟩ := cert.cover b (mem_erase.mpr ⟨he, hb⟩) hn
          exact ⟨y, inter_subset_inter_right (subset_insert _ _) hy⟩
      · intro b hb
        have hn : x ∉ F b := by
          intro hm
          have hp : 0 < load F A x := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hm⟩⟩
          omega
        have sub : insert x J ∩ F b ⊆ J ∩ F b := by
          intro y hy
          obtain ⟨hyj, hyb⟩ := mem_inter.mp hy
          exact mem_inter.mpr ⟨(mem_insert.mp hyj).resolve_left (fun e => hn (e ▸ hyb)), hyb⟩
        exact fun y hy z hz' => cert.unique b hb y (sub hy) z (sub hz')
    · let v := fun x => if x ∈ F a then w x - 1 else w x
      obtain ⟨A, J, cert⟩ := step v
      obtain ⟨K, hK, hu, hc⟩ := prune C l r a J
      have hna : a ∉ A := fun hm => (mem_erase.mp (cert.accepted hm)).1 rfl
      have inc (x : γ) : load F (insert a A) x = load F A x + (if x ∈ F a then 1 else 0) := by
        by_cases hx : x ∈ F a <;> simp [load, filter_insert, hx, hna]
      have restore (x : γ) : v x + (if x ∈ F a then 1 else 0) = w x := by
        by_cases hx : x ∈ F a
        · have hn : w x ≠ 0 := fun he => h ⟨x, hx, he⟩
          simp only [v, hx, ↓reduceIte]
          omega
        · simp [v, hx]
      refine ⟨insert a A, K, insert_subset ha (cert.accepted.trans (erase_subset _ _)),
        ?_, hK.trans cert.selected, ?_, ?_, ?_⟩
      · intro x
        exact (inc x).trans_le ((Nat.add_le_add_right (cert.feasible x) _).trans_eq (restore x))
      · intro x hx
        exact (inc x).trans ((congrArg (· + _) (cert.tight x (hK hx))).trans (restore x))
      · intro b hb hn
        simp only [mem_insert, not_or] at hn
        exact hc b (hmin b hb) (cert.cover b (mem_erase.mpr ⟨hn.1, hb⟩) hn.2)
      · intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · exact hu
        · have sub : K ∩ F b ⊆ J ∩ F b := inter_subset_inter_right hK
          exact fun x hx y hy => cert.unique b hb x (sub hx) y (sub hy)

/-- Exact min-max equality for arbitrary finite interval families and unequal budgets. -/
theorem interval_cut_price (S : Finset α) (C : Finset γ) (l r : α → γ) (w : γ → ℕ) :
    ∃ A ⊆ S, Feasible (intervals C l r) w A ∧
      (S \ A).card = cutPrice (intervals C l r) w S C := by
  obtain ⟨A, _, h⟩ := interval_certificate S C l r w
  exact ⟨A, h.accepted, h.feasible, h.exact_price⟩

end Intervals

end AffineMemory
