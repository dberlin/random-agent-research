module

public import LevelMatchLevels
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

variable {r L v n t : ℕ}

/-- Positive groups use offsets, so offset zero means level one. Only
levels through L occur in any priced tuple. -/
abbrev Cell (v n : ℕ) := Fin v ⊕ ℕ × Fin n
abbrev Point (r v n : ℕ) := Fin r → Cell v n

def level : Cell v n → ℕ
  | .inl _ => 0
  | .inr (a,_) => a+1

def weight (x : Point r v n) := ∑ i, level (x i)
abbrev Mark (r v n L : ℕ) := {x : Point r v n // weight x = L}

structure Selection (r v n : ℕ) where
  zero : Fin r → Box v
  pos : Group r → Box n

def budget (r v n L : ℕ) := r*(v-1)+L*n

namespace Selection
variable (S : Selection r v n)

def cost (L : ℕ) := (∑ i, #(S.zero i)) + ∑ g ∈ groups r L, #(S.pos g)

def omits (i : Fin r) : Cell v n → Prop
  | .inl x => x ∉ S.zero i
  | .inr (a,x) => x ∉ S.pos (i,a)

def uncovered (x : Point r v n) := ∀ i, S.omits i (x i)

structure Feasible (L : ℕ) (P : Pack r n) : Prop where
  low : ∀ x, S.uncovered x → L ≤ weight x
  base : ∀ i, v-1 ≤ #(S.zero i)
  matching : ∀ a : Fin r → ℕ, (∑ i, a i)+1=L → Meets P (fun i => S.pos (i,a i))

def full (L : ℕ) := (groups r L).filter fun g => #(S.pos g) = n
def extra (i : Fin r) : ℕ := if #(S.zero i) = v then 1 else 0

def near (L t : ℕ) := (groups r L).filter fun g => n - #(S.pos g) < t

lemma in_groups {a : Fin r → ℕ} (ha : (∑ i, a i)+1=L) (i : Fin r) : (i,a i) ∈ groups r L := by
  have h : a i ≤ ∑ j, a j := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp; omega)⟩

/-- If there are at most L full groups, choose the first available vertex
on each axis. The low-sum constraints force the resulting tuple to be a mark. -/
lemma expose {P : Pack r n} (hf : S.Feasible L P)
    (h : (∑ i, S.extra i) + #(S.full L) ≤ L) : ∃ x : Mark r v n L, S.uncovered x.val := by
  let F := S.full L
  have one (i : Fin r) : ∃ x, S.omits i x ∧ level x ≤ S.extra i + #(row F i) := by
    by_cases hi : #(S.zero i) = v
    · obtain ⟨a,ha,hg⟩ := first_gap F i
      have b : S.extra i + #(row F i) ≤ L := by
        apply le_trans _ h
        exact Nat.add_le_add (single_le_sum (f := S.extra) (fun _ _ => Nat.zero_le _) (mem_univ _))
          (card_filter_le _ _)
      have e : S.extra i = 1 := by simp [extra,hi]
      have hal : a < L := by omega
      have hn : #(S.pos (i,a)) ≠ n := fun eq => hg (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr hal⟩,eq⟩)
      have hle := card_le_univ (S.pos (i,a))
      rw [Fintype.card_fin] at hle
      obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
        (show #(S.pos (i,a)) < #(univ : Box n) by simp; omega)
      exact ⟨.inr (a,x),hx,by rw [level]; omega⟩
    · have hle := card_le_univ (S.zero i)
      rw [Fintype.card_fin] at hle
      obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
        (show #(S.zero i) < #(univ : Box v) by simp; omega)
      exact ⟨.inl x,hx,Nat.zero_le _⟩
  choose x hx hb using one
  have e := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_add_distrib, sum_rows] at e
  exact ⟨⟨x,le_antisymm (e.trans h) (hf.low x hx)⟩,hx⟩

lemma positive_cost {P : Pack r n} (hv : 0 < v) (hf : S.Feasible L P)
    (hc : S.cost L ≤ budget r v n L) :
    (∑ i, S.extra i) + (∑ g ∈ groups r L, #(S.pos g)) ≤ L*n := by
  have e (i : Fin r) : #(S.zero i) = (v-1)+S.extra i := by
    have h := hf.base i
    have h' := card_le_univ (S.zero i)
    rw [Fintype.card_fin] at h'
    unfold extra
    split <;> omega
  unfold cost budget at hc
  simp_rw [e] at hc
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin] at hc
  change r*(v-1) + _ + _ ≤ _ at hc
  omega

lemma near_size {P : Pack r n} (hr : 2 ≤ r) (hv : 0 < v) (hp : Good P L t)
    (hf : S.Feasible L P) (hc : S.cost L ≤ budget r v n L) :
    Covers L (S.near L t) ∧ #(S.near L t) = L := by
  have h : Covers L (S.near L t) := by
    intro a ha
    obtain ⟨i,hi⟩ := hp.dense _ (hf.matching a ha)
    exact ⟨i,mem_filter.mpr ⟨in_groups ha i,hi⟩⟩
  refine ⟨h,le_antisymm ?_ (transversal hr h)⟩
  by_contra! large
  have b := S.positive_cost hv hf hc
  have sub : S.near L t ⊆ groups r L := filter_subset _ _
  have price : (L+1)*(n-t) ≤ L*n := by
    apply le_trans (Nat.mul_le_mul_right _ large)
    calc
      _ = ∑ _ ∈ S.near L t, (n-t) := by rw [sum_const]; rfl
      _ ≤ ∑ g ∈ S.near L t, #(S.pos g) := by
        apply sum_le_sum
        intro g hg
        have h' := (mem_filter.mp hg).2
        omega
      _ ≤ ∑ g ∈ groups r L, #(S.pos g) := sum_le_sum_of_subset sub
      _ ≤ _ := by omega
  rw [Nat.mul_sub, add_mul, one_mul] at price
  have := hp.gap
  omega

/-- Charge one for every full group, and refund only omissions beyond the
first. Outside selections must be financed from these refunds. -/
lemma refunds {P : Pack r n} (hv : 0 < v) (hp : Good P L t)
    (hf : S.Feasible L P) (hc : S.cost L ≤ budget r v n L) (e : #(S.near L t) = L)
    (m : ℕ) (hm : ∀ g ∈ S.near L t, n - #(S.pos g) ≤ m) :
    (∑ i, S.extra i) + #(S.full L) + (∑ g ∈ groups r L \ S.near L t, #(S.pos g)) ≤
      L + L*(m-1) := by
  let E := S.near L t
  have eq : E.filter (fun g => #(S.pos g) = n) = S.full L := by
    ext g
    simp only [E,near,full,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by rw [h.2,Nat.sub_self]; exact hp.threshold⟩,h.2⟩⟩
  have b := S.positive_cost hv hf hc
  rw [← sum_sdiff (show E ⊆ groups r L from filter_subset _ _)] at b
  have bound : (∑ g ∈ E, (n + if #(S.pos g) = n then 1 else 0)) ≤
      ∑ g ∈ E, (#(S.pos g) + 1 + (m-1)) := by
    apply sum_le_sum
    intro g hg
    have := hm g hg
    split <;> omega
  rw [sum_add_distrib, ← sum_filter, eq, sum_add_distrib, sum_add_distrib,
    sum_const, sum_const, sum_const, sum_const] at bound
  change #E*n + #(S.full L)*1 ≤ (∑ g ∈ E, #(S.pos g)) + #E*1 + #E*(m-1) at bound
  change #E = L at e
  rw [e, mul_one, mul_one] at bound
  change _ + (∑ g ∈ groups r L \ E, #(S.pos g)) ≤ _
  omega

/-- Deterministic budget obstruction. The sparse test is applied to the
private tuple of a group with a maximum number of omissions. -/
theorem lower {P : Pack r n} (hr : 2 ≤ r) (hv : 0 < v) (hL : 0 < L)
    (hp : Good P L t) (hf : S.Feasible L P) (hc : S.cost L ≤ budget r v n L) :
    ∃ x : Mark r v n L, S.uncovered x.val := by
  obtain ⟨cover,e⟩ := S.near_size hr hv hp hf hc
  let E := S.near L t
  let O := groups r L \ E
  let holes (g : Group r) := n - #(S.pos g)
  obtain ⟨g,hg,hm⟩ := exists_max_image E holes (card_pos.mp (e.symm ▸ hL))
  have h := S.refunds hv hp hf hc e (holes g) hm
  apply S.expose hf
  by_contra! tooMany
  have outside : (∑ u ∈ O, #(S.pos u)) ≤ L*(holes g-1) := by
    change _ + (∑ u ∈ O, #(S.pos u)) ≤ L + L*(holes g-1) at h
    omega
  obtain ⟨a,ha,he,hj⟩ := private_tuple hr cover e hg
  have anchor : n - #(S.pos (g.1,a g.1)) < t := by
    rw [he]
    exact (mem_filter.mp hg).2
  have small := hp.sparse _ (hf.matching a ha) g.1 anchor (O.biUnion S.pos)
    (fun j hne => subset_biUnion_of_mem S.pos (show (j,a j) ∈ O from
      mem_sdiff.mpr ⟨in_groups ha j,hj j hne⟩)) (by
        rw [he]
        exact card_biUnion_le.trans outside)
  rw [he] at small
  have hm' : holes g - 1 = 0 := Nat.sub_eq_zero_of_le small
  rw [hm',mul_zero] at h
  omega

#check lower
#print axioms lower
#check expose
#print axioms expose
#check refunds
#print axioms refunds
end Selection
end SliceCore.LevelMatch
