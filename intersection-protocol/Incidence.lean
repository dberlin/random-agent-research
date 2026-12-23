import Types
import SelectionTree

/-! Theorem 11, deterministic part. Start from the actual incidence types, find
the scale, select a common threshold and finish with the original layer packing. -/
namespace IntersectionProtocol.Types
open Finset Layer Blocks Threshold
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The bounds use `b = ⌈log d⌉`, not a hidden logarithm in `w` or `n`. -/
def typeCost (w q b : ℕ) :=
  w + (2*(b+1)*Core.bits q b +
    ((2*(16*w*q+2+2*w)+w)*(2*b+1) + (2*b+1)*(1+2*(4*b+4))) +
    (b+1)*cost w (4*w*1) (2*b))

omit [Fintype α] in
theorem direct (P : Finset (Finset α)) (col : Finset α → Bool) (k : ℕ) :
    Can (P.card+1) (inputs k P) (fun x y => col (x ∩ y)) := by
  rw [add_comm]
  refine Can.send false P.card P.powerset (fun I x => P.filter (· ⊆ x) = I)
    (by rw [card_powerset]) (fun x _ _ => ⟨_, mem_powerset.mpr (filter_subset _ _), rfl⟩) ?_
  intro I _
  have eq (x y) (hz : x ∩ y ∈ P) (hi : P.filter (· ⊆ x) = I) : inside I y = x ∩ y := by
    subst I
    apply Subset.antisymm
    · intro e he
      obtain ⟨S, hs, hx⟩ := mem_biUnion.mp he
      obtain ⟨hm, hy⟩ := mem_filter.mp hs
      exact subset_inter (mem_filter.mp hm).2 hy hx
    · exact fun e he => mem_biUnion.mpr ⟨x ∩ y, mem_filter.mpr
        ⟨mem_filter.mpr ⟨hz, inter_subset_left⟩, inter_subset_right⟩, he⟩
  refine Can.ask true (fun y => col (inside I y) = true) (Can.constant true ?_) (Can.constant false ?_)
  · intro x y h
    exact Eq.symm ((congrArg col (eq x y h.1.1.2.2 h.1.2)).symm.trans h.2)
  · intro x y h
    exact Eq.symm (Bool.eq_false_iff.mpr fun ht => h.2 ((congrArg col (eq x y h.1.1.2.2 h.1.2)).trans ht))

theorem selection_le (p w q b : ℕ) (hp : p ≤ 2^(2*b)) :
    selectionCost (height (grid p).card) p ⌈(16*(w : ℝ)*q+1)+1+2*w⌉₊ w ≤
      (2*(16*w*q+2+2*w)+w)*(2*b+1) + (2*b+1)*(1+2*(4*b+4)) := by
  have ht : ⌈(16*(w : ℝ)*q+1)+1+2*w⌉₊ ≤ 16*w*q+2+2*w := by
    apply Nat.ceil_le.mpr; push_cast; linarith
  have hg : (grid p).card = p := by simp [grid]
  have hh : height p ≤ 2*b+1 := max_le (by omega) ((Nat.clog_le_of_le_pow hp).trans (by omega))
  have hl : Nat.clog 2 (p+1) ≤ 2*b+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have : 0 < 2^(2*b) := by positivity
    omega
  have hm : Nat.clog 2 (4*height p*p+1) ≤ 4*b+4 := by
    apply Nat.clog_le_of_le_pow
    have h1 := hh.trans (Nat.lt_two_pow_self (n := 2*b+1)).le
    have h2 := Nat.mul_le_mul h1 hp
    rw [← pow_add] at h2
    rw [show 4*b+4 = (2*b+1+2*b)+3 by omega, pow_add]
    have : 0 < 2^(2*b+1+2*b) := by positivity
    rw [mul_assoc]
    omega
  rw [selectionCost, roundCost, hg]
  gcongr

theorem protocol (P : Finset (Finset α)) (col : Finset α → Bool) (k g w : ℕ)
    (hg : Fintype.card α = 2*k+g) (hw : 0 < w)
    (width : ∀ Z ∈ P, (parts P Z).card ≤ w) :
    ∃ t : Tree (Finset α) (Finset α) Bool,
      t.depth ≤ typeCost w (Core.order P col k g) (Nat.clog 2 P.card) ∧
      ∀ x y, x.card = k → y.card = k → x ∩ y ∈ P → t.eval x y = col (x ∩ y) := by
  let q := Core.order P col k g
  let b := Nat.clog 2 P.card
  let p := Fintype.card ↥(blocks P)
  let F := fun x y : Finset α => col (x ∩ y)
  suffices h : Can (typeCost w q b) (inputs k P) F by
    obtain ⟨t, ht, he⟩ := h
    exact ⟨t, ht, fun x y hx hy hz => he x y ⟨hx, hy, hz⟩⟩
  by_cases small : w ≤ P.card
  case neg => exact (direct P col k).mono (by unfold typeCost; omega) fun _ _ => id
  have hp : p = (blocks P).card := Fintype.card_coe _
  have bound : p ≤ 2^(2*b) := by
    rw [hp, two_mul, pow_add]
    have h : P.card ≤ 2^b := Nat.le_pow_clog one_lt_two _
    exact (card_biUnion_le_card_mul P (parts P) w width).trans (Nat.mul_le_mul h (small.trans h))
  have hq : 0 < q := Nat.succ_pos _
  have dict := dictionary P g w q hw hq width
  have dim : Nat.clog 2 (blocks P).card ≤ 2*b := Nat.clog_le_of_le_pow (hp ▸ bound)
  let sc := selectionCost (height (grid p).card) p ⌈(16*(w : ℝ)*q+1)+1+2*w⌉₊ w
  let c := 2*(b+1)*Core.bits q b
  have run : Can (c+sc+(b+1)*cost w (4*w*1) (Nat.clog 2 (blocks P).card)) (inputs k P) F := by
    refine dict.locate k hg F _ ?_
    intro s
    let E := fun x y => inputs k P x y ∧ best P (blocks P) g w (x ∩ y) = s
    have bounds (x y) (h : E x y) : g+(x ∩ y).card ≤ s ∧ s ≤ 2*(g+(x ∩ y).card) := by
      rw [← h.2]
      exact bracket _ _ _ _ q hw hq _ h.1.2.2 (dict.approx _ h.1.2.2)
    by_cases pos : 0 < p ∧ 0 < s
    case neg =>
      refine Can.constant (col ∅) fun x y h => congrArg col (Eq.symm (card_eq_zero.mp ?_))
      by_contra hn
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
      have hb : (blocks P).Nonempty := ⟨cell P e, mem_biUnion.mpr ⟨x ∩ y, h.1.2.2, mem_image_of_mem _ he⟩⟩
      exact pos ⟨hp.symm ▸ card_pos.mpr hb, by have := (bounds x y h).1; omega⟩
    let D := name P
    let I := tested univ D w q s
    let A := fun x => bits p I D x
    let B := fun y => bits p I D yᶜ
    let R := fun x y => selected (grid p) (A x) (B y) w (16*w*q+1)
    have spec (x y) (h : E x y) := incidence_core D x y k g w q s pos.1 hq
      h.1.1 h.1.2.1 hg (bounds x y h).1 (bounds x y h).2 pos.2 (dis P)
      ((count P _).trans (width _ h.1.2.2)) (cover P h.1.2.2)
    have cap (x y) (h : E x y) : (R x y).card ≤ w := by
      have eq : R x y = contained I D (x ∩ y) := (spec x y h).1
      rw [eq]
      have sub : contained I D (x ∩ y) ⊆ contained univ D (x ∩ y) :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      exact (card_le_card sub).trans ((count P _).trans (width _ h.1.2.2))
    obtain ⟨t, ht, he⟩ := selected_tree (grid p) ⟨p, mem_Ioc.mpr ⟨pos.1, le_rfl⟩⟩ A B w (16*w*q+1) w
    refine Can.follow t sc ht ?_
    intro J
    obtain ⟨u, hu, eu⟩ := Core.protocol P col k g (J.biUnion D)
    refine ⟨u, hu, fun x y h => ?_⟩
    have eq : R x y = J := (he x y (cap x y h.1)).symm.trans h.2
    subst J
    exact eu x y h.1.1.1 h.1.1.2.2 (spec x y h.1).2.1 (spec x y h.1).2.2
  refine run.mono ?_ fun _ _ => id
  have s := selection_le p w q b bound
  have cc : cost w (4*w*1) (Nat.clog 2 (blocks P).card) ≤ cost w (4*w*1) (2*b) := by
    unfold cost Buckets.bits Buckets.rows; gcongr
  unfold typeCost
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left s c) (Nat.mul_le_mul_left (b+1) cc)) (Nat.le_add_left _ _)
end IntersectionProtocol.Types
