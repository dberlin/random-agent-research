module

public import SplitBudget
public import Expectation

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S x : Word I} {b : Bool} {r n : ℕ}

omit [DecidableEq I] in
lemma site_counts (x : Word I) : Fintype.card (Sites x true) = ones x ∧
    Fintype.card (Sites x false) + ones x = Fintype.card I := by
  have e : Fintype.card (Sites x false) = ones (antipode x) := by
    rw [ones_card]
    simp [Sites,antipode]
  exact ⟨(ones_card x).symm,by rw [e,add_comm,ones_opposite]⟩

def unused (S x : Word I) (b : Bool) := univ.filter fun a => x a = b ∧ S a = b

omit [DecidableEq I] in
lemma initial (S : Word I) (b : Bool) : (unused S S b).card = Fintype.card (Sites S b) := by
  simp [unused,Sites,Fintype.card_subtype]

omit [DecidableEq I] in
lemma unused_sites (S x : Word I) (b : Bool) :
    Fintype.card (Sites (splitWord S x b) b) = (unused S x b).card := by
  let e : Sites (splitWord S x b) b ≃ ↥(unused S x b) :=
    { toFun := fun a => ⟨a.val.val,mem_filter.mpr ⟨mem_univ _,a.val.property,a.property⟩⟩
      invFun := fun a => ⟨⟨a.val,(mem_filter.mp a.property).2.1⟩,(mem_filter.mp a.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rwa [Fintype.card_coe] at h

omit [DecidableEq I] in
lemma turn_price (S x : Word I) (b : Bool) :
    turnWeight S x b = splitCost (Fintype.card (Sites x b)) (unused S x b).card := by
  have h := unused_sites S x b
  obtain ⟨t,f⟩ := site_counts (splitWord S x b)
  unfold turnWeight splitCost
  dsimp only
  congr 3
  cases b
  · rw [← h,min_comm]
    congr 1 <;> omega
  · rw [← h,t]

lemma pick (h : (unused S x b).card = n+1) :
    ∃ i, x i = b ∧ S i = b ∧ (unused S (flip x i) b).card = n ∧
      unused S (flip x i) (!b) = unused S x (!b) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (unused S x b).card by omega)
  obtain ⟨hx,hs⟩ := (mem_filter.mp hi).2
  refine ⟨i,hx,hs,?_,?_⟩
  · have eq : unused S (flip x i) b = (unused S x b).erase i := by
      ext a
      rw [unused,unused,mem_filter,mem_erase,mem_filter]
      by_cases ha : a = i <;> simp [flip,ha,hx]
    rw [eq,card_erase_of_mem hi,h,Nat.add_sub_cancel]
  · ext a
    rw [unused,unused,mem_filter,mem_filter]
    by_cases ha : a = i <;> simp [flip,ha,hs]

omit [Fintype I] in
lemma prepend {i : I} {p : List I} (eq : x i = S i) (nd : p.Nodup)
    (rem : Remaining S (flip x i) p) : (i::p).Nodup ∧ Remaining S x (i::p) := by
  refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
  · rw [rem]; simp [flip,eq]
  · intro a; by_cases e : a = i
    · subst a; simp [eq]
    · simp [rem a,flip,e]

omit [DecidableEq I] in
lemma active (size : Fintype.card I = 2*r+1) (wt : ones x = r+b.toNat) :
    Fintype.card (Sites x b) = r+1 := by
  obtain ⟨t,f⟩ := site_counts x
  cases b <;> simp at wt <;> omega

/-- Each pair of successive turns uses the same unused count on opposite sides. -/
def PairedPrices (S x : Word I) (b : Bool) (r n : ℕ) (l : List I) : Prop :=
  ∀ (g : Word I → Bool → ℝ) (p : Bool → ℕ → ℝ),
    (∀ y c, ones y = r + c.toNat → g y c = p c (unused S y c).card) →
      tour g x b l = ∑ i ∈ range n, (p (!b) (i+1) + p b (i+1))

private lemma build (size : Fintype.card I = 2*r+1) (wt : ones x = r+b.toNat)
    (first : (unused S x b).card = n+1) (other : (unused S x (!b)).card = n) :
    ∃ i l, (i::l).Nodup ∧ Remaining S x (i::l) ∧ Zig x b (i::l) ∧
      budget S x b (i::l) = 2 * splitSum r n ∧ PairedPrices S x b r n (i::l) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨i,xi,si,none,unchanged⟩ := pick first
    have rem : Remaining S (flip x i) [] := by
      intro a
      simp only [List.not_mem_nil,false_iff]
      intro e
      have empty : unused S (flip x i) (S a) = ∅ := by
        by_cases h : S a = b
        · rw [h,card_eq_zero.mp none]
        · have neg : S a = !b := by cases b <;> cases v : S a <;> simp_all only [Bool.not_true,
            Bool.not_false,not_true_eq_false]
          rw [neg,unchanged,card_eq_zero.mp other]
      have mem : a ∈ unused S (flip x i) (S a) := mem_filter.mpr ⟨mem_univ _,e,rfl⟩
      rw [empty] at mem
      exact notMem_empty a mem
    obtain ⟨nd,h⟩ := prepend (xi.trans si.symm) List.nodup_nil rem
    exact ⟨i,[],nd,h,by simp [Zig,xi],by simp [budget,splitSum],by simp [PairedPrices,tour]⟩
  | succ n ih =>
    obtain ⟨i,xi,si,rest,stay⟩ := pick first
    have more := (congrArg Finset.card stay).trans other
    obtain ⟨j,yj,sj,tail,keep⟩ := pick more
    rw [Bool.not_not] at keep
    have z : Zig x b [i,j] := by simp [Zig,xi,yj]
    obtain ⟨k,l,nd,rem,zig,cost,prices⟩ := ih (z.pair.1.trans wt) ((congrArg Finset.card keep).trans rest) tail
    obtain ⟨nd',rem'⟩ := prepend (yj.trans sj.symm) nd rem
    obtain ⟨nd'',rem''⟩ := prepend (xi.trans si.symm) nd' rem'
    refine ⟨i,j::k::l,nd'',rem'',?_,?_,?_⟩
    · rw [Zig,Zig,Bool.not_not]; exact ⟨xi,yj,zig⟩
    · rw [budget,budget,Bool.not_not,cost,turn_price,turn_price,active size (z.next wt),
        active size (z.pair.1.trans wt),more,keep,rest,splitSum_succ]
      ring
    intro g p eq
    rw [tour,tour,Bool.not_not,prices g p eq,eq _ _ (z.next wt),eq _ _ (z.pair.1.trans wt),
      more,keep,rest,sum_range_succ]
    ring

/-- The two active colours each see exactly one copy of the entire split sum. -/
theorem two_order (size : Fintype.card I = 2*r+1) (wt : ones S = r+b.toNat) :
    ∃ i l, Full (i::l) ∧ Zig S b (i::l) ∧ budget S S b (i::l) = 2 * splitSum r r ∧
      PairedPrices S S b r r (i::l) := by
  have other : (unused S S (!b)).card = r := by
    rw [initial]
    obtain ⟨t,f⟩ := site_counts S
    cases b <;> simp at wt ⊢ <;> omega
  obtain ⟨i,l,nd,rem,z,cost,prices⟩ := build size wt ((initial S b).trans (active size wt)) other
  exact ⟨i,l,⟨nd,fun a => (rem a).mpr rfl⟩,z,cost,prices⟩

/-- Theorem 3, odd dimension, on either free layer. -/
theorem two_layers {f : Word I → Bool} (band : Band f r 1) (size : Fintype.card I = 2*r+1)
    (pos : 0 < r) (b : Bool) :
    layerMean (r+b.toNat) (fun s => Real.exp (((deficit f s - 2 : ℕ) : ℝ)^2 /
      (128 * ((r:ℝ)+1)))) ≤ 2 := by
  obtain ⟨S,hS⟩ := layer_nonempty (J := I) (w := r+b.toNat) (by cases b <;> simp <;> omega)
  have wt := mem_layer.mp hS
  obtain ⟨i,l,full,zig,cost,_⟩ := two_order size wt
  have h := two_template band wt full zig
  rw [wt,cost] at h
  have p := splitSum_pos pos
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun s _ => Real.exp_le_exp.mpr ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [split_sum r])

end
end GeodesicConsensus.Reference
