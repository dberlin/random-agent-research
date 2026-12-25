module

public import LevelMatchBudget

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch.Selection
open Finset Classical

variable {r v n L t : ℕ} (S : Selection r v n)

/-- If the total number of full groups were smaller than L, exposure at
that smaller level would contradict the low-sum constraints. -/
lemma full_lower (hf : S.Feasible L ∅) : L ≤ (∑ i, S.extra i) + #(S.full L) := by
  let k := (∑ i, S.extra i) + #(S.full L)
  by_contra! h
  change k < L at h
  have sub : S.full k ⊆ S.full L := by
    intro g hg
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    obtain ⟨hi,ha⟩ := mem_product.mp hg
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_range.mpr ((mem_range.mp ha).trans h)⟩,he⟩
  have hk : S.Feasible k ∅ :=
    ⟨fun x hx => h.le.trans (hf.low x hx),hf.base,by simp [Meets]⟩
  obtain ⟨x,hx⟩ := S.expose hk (Nat.add_le_add_left (card_le_card sub) _)
  exact h.not_ge (x.property ▸ hf.low x hx)

/-- Only the dense test on each individual tuple is needed here. -/
lemma tuple_near_size (hr : 2 ≤ r) (hv : 0 < v) (gap : (L+1)*t < n)
    (hf : S.Feasible L ∅) (hc : S.cost L ≤ budget r v n L)
    (hd : ∀ a : Fin r → ℕ, (∑ i, a i)+1 = L → ∃ i, n - #(S.pos (i,a i)) < t) :
    Covers L (S.near L t) ∧ #(S.near L t) = L := by
  have cover : Covers L (S.near L t) := by
    intro a ha
    obtain ⟨i,hi⟩ := hd a ha
    exact ⟨i,mem_filter.mpr ⟨in_groups ha i,hi⟩⟩
  refine ⟨cover,le_antisymm ?_ (transversal hr cover)⟩
  by_contra! large
  have b := S.positive_cost hv hf hc
  have price : (L+1)*(n-t) ≤ L*n := by
    calc
      _ ≤ #(S.near L t)*(n-t) := Nat.mul_le_mul_right _ large
      _ = ∑ _ ∈ S.near L t, (n-t) := by rw [sum_const]; rfl
      _ ≤ ∑ g ∈ S.near L t, #(S.pos g) := by
        apply sum_le_sum
        intro g hg
        have := (mem_filter.mp hg).2
        omega
      _ ≤ ∑ g ∈ groups r L, #(S.pos g) := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := by omega
  rw [Nat.mul_sub,add_mul,one_mul] at price
  omega

/-- Exact accounting, before any sparse test: outside selections and
full groups beyond L must both be paid for by omissions beyond the first. -/
lemma tuple_refunds (hv : 0 < v) (ht : 0 < t) (hf : S.Feasible L ∅)
    (hc : S.cost L ≤ budget r v n L) (e : #(S.near L t) = L) :
    (∑ i, S.extra i) + #(S.full L) + (∑ g ∈ groups r L \ S.near L t, #(S.pos g)) ≤
      L + (∑ g ∈ S.near L t, (n - #(S.pos g) - 1)) ∧
    (∑ g ∈ groups r L \ S.near L t, #(S.pos g)) ≤
      ∑ g ∈ S.near L t, (n - #(S.pos g) - 1) := by
  let E := S.near L t
  have eq : E.filter (fun g => #(S.pos g) = n) = S.full L := by
    ext g
    simp only [E,near,full,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by rw [h.2,Nat.sub_self]; exact ht⟩,h.2⟩⟩
  have balance : (∑ g ∈ E, (n + if #(S.pos g) = n then 1 else 0)) =
      ∑ g ∈ E, (#(S.pos g) + 1 + (n - #(S.pos g) - 1)) := by
    apply sum_congr rfl
    intro g _
    have h := card_le_univ (S.pos g)
    rw [Fintype.card_fin] at h
    split <;> omega
  rw [sum_add_distrib,← sum_filter,eq,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,sum_const] at balance
  change #E*n + #(S.full L)*1 = (∑ g ∈ E, #(S.pos g)) + #E*1 +
    (∑ g ∈ E, (n - #(S.pos g) - 1)) at balance
  change #E = L at e
  rw [e,mul_one,mul_one] at balance
  have b := S.positive_cost hv hf hc
  rw [← sum_sdiff (show E ⊆ groups r L from filter_subset _ _)] at b
  have := S.full_lower hf
  unfold E at balance b
  constructor <;> omega

private lemma other_cost (a : Fin r → ℕ) (ha : (∑ i, a i)+1 = L) (i : Fin r)
    (hj : ∀ j, j ≠ i → (j,a j) ∉ S.near L t) :
    (∑ j ∈ univ.erase i, #(S.pos (j,a j))) ≤
      ∑ g ∈ groups r L \ S.near L t, #(S.pos g) := by
  let f (j : Fin r) : Group r := (j,a j)
  have sub : (univ.erase i).image f ⊆ groups r L \ S.near L t := by
    intro g hg
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hg
    exact mem_sdiff.mpr ⟨in_groups ha j,hj j (mem_erase.mp hj').1⟩
  have h := sum_le_sum_of_subset (f := fun g => #(S.pos g)) sub
  rw [sum_image (fun _ _ _ _ he => congrArg Prod.fst he)] at h
  exact h

variable (hr : 2 ≤ r) (hv : 0 < v) (hL : 0 < L) (ht : 0 < t) (gap : (L+1)*t < n)
    (hf : S.Feasible L ∅) (hc : S.cost L ≤ budget r v n L)
    (hp : ∀ a : Fin r → ℕ, (∑ i, a i)+1 = L →
      (∃ i, n - #(S.pos (i,a i)) < t) ∧
      (∀ i, n - #(S.pos (i,a i)) < t →
        (∑ j ∈ univ.erase i, #(S.pos (j,a j))) ≤ L*(n - #(S.pos (i,a i))-1) →
        n - #(S.pos (i,a i)) ≤ 1))
include hr hv hL ht gap hf hc hp

/-- The tests may come from unrelated packs on the different tuples.
Apply the sparse test only to a private tuple for a maximizer of omissions. -/
theorem tuple_consequences :
    Covers L (S.near L t) ∧ #(S.near L t) = L ∧
    (∑ g ∈ groups r L \ S.near L t, #(S.pos g)) ≤
      (∑ g ∈ S.near L t, (n - #(S.pos g) - 1)) ∧
    (∀ g ∈ S.near L t, n - #(S.pos g) ≤ 1) ∧
    (∑ g ∈ groups r L \ S.near L t, #(S.pos g)) = 0 ∧
    (∑ i, S.extra i) + #(S.full L) = L := by
  obtain ⟨cover,e⟩ := S.tuple_near_size hr hv gap hf hc (fun a ha => (hp a ha).1)
  obtain ⟨account,refund⟩ := S.tuple_refunds hv ht hf hc e
  let E := S.near L t
  let holes (g : Group r) := n - #(S.pos g)
  obtain ⟨g,hg,hm⟩ := exists_max_image E holes (card_pos.mp (e.symm ▸ hL))
  have bound : (∑ u ∈ S.near L t, (n - #(S.pos u) - 1)) ≤ L*(holes g-1) := by
    calc
      _ ≤ ∑ _ ∈ S.near L t, (holes g - 1) :=
        sum_le_sum fun u hu => Nat.sub_le_sub_right (hm u hu) 1
      _ = _ := by rw [sum_const,e]; rfl
  obtain ⟨a,ha,he,hj⟩ := private_tuple hr cover e hg
  have anchor : n - #(S.pos (g.1,a g.1)) < t := by
    rw [he]
    exact (mem_filter.mp hg).2
  have small := (hp a ha).2 g.1 anchor (by
    rw [he]
    exact (S.other_cost a ha g.1 hj).trans (refund.trans bound))
  rw [he] at small
  have zero : holes g - 1 = 0 := Nat.sub_eq_zero_of_le small
  rw [zero,mul_zero] at bound
  have := S.full_lower hf
  exact ⟨cover,e,refund,fun u hu => (hm u hu).trans small,
    Nat.eq_zero_of_le_zero (refund.trans bound),by omega⟩

/-- The deterministic budget obstruction with tuple-specific tests. -/
theorem lower_of_tuples : ∃ x : Mark r v n L, S.uncovered x.val := by
  obtain ⟨_,_,_,_,_,count⟩ := S.tuple_consequences hr hv hL ht gap hf hc hp
  exact S.expose hf count.le

#check full_lower
#print axioms full_lower
#check tuple_near_size
#print axioms tuple_near_size
#check tuple_refunds
#print axioms tuple_refunds
#check tuple_consequences
#print axioms tuple_consequences
#check lower_of_tuples
#print axioms lower_of_tuples
end SliceCore.LevelMatch.Selection
