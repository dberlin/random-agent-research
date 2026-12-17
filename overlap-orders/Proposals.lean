module
public import XorOrders
@[expose] public section
namespace Overlap.Proposals
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev Row (n : ℕ) := Fin (2^n)
abbrev Record (n : ℕ) := Option (Row n × Word n)
abbrev Seed (n : ℕ) := Word n × Word n

def hit (x y : Share n) (i : Row n) : Word n := fun j => Bool.xor (x i j) (y i j)
def values (x y : Share n) := univ.image (hit x y)

theorem absent (x y : Share n) (z : Word n) : z ∈ missing n x y ↔ z ∉ values x y := by
  simp [missing,values,ne_eq,eq_comm]; rfl

def left : Record n → Share n → Prop
  | none, _ => True
  | some (i,w), x => x i=w

def right (z : Word n) : Record n → Share n → Prop
  | none, _ => True
  | some (i,w), y => (fun j => Bool.xor (w j) (y i j))=z

def label (s : Seed n) : Record n → Word n
  | none => s.1
  | some _ => s.2

def priority : Record n → ℕ
  | none => Fintype.card (Row n × Word n)
  | some i => (Fintype.equivFin _ i).val

theorem inj : Function.Injective (priority (n:=n)) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact ((Fintype.equivFin _ j).isLt.ne h.symm).elim
  · exact ((Fintype.equivFin _ i).isLt.ne h).elim
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext h))

def eligible (z : Word n) (x y : Share n) := univ.filter fun i => left i x ∧ right z i y

theorem all (z : Word n) (x y : Share n) : none ∈ eligible z x y :=
  mem_filter.mpr ⟨mem_univ _,trivial,trivial⟩

def first (z : Word n) (x y : Share n) : Record n :=
  (exists_min_image (eligible z x y) priority ⟨none,all z x y⟩).choose

theorem least (z : Word n) (x y : Share n) : first z x y ∈ eligible z x y ∧
    ∀ j ∈ eligible z x y,priority (first z x y) ≤ priority j :=
  (exists_min_image (eligible z x y) priority ⟨none,all z x y⟩).choose_spec

def deck (s : Seed n) : Family (Share n) (Share n) (Word n) (Record n) :=
  ⟨left,right s.1,label s,fun i j => priority i < priority j,first s.1⟩

theorem count (s : Seed n) (x y : Share n) :
    ((deck s).active x y).card = 1+∑ i,if hit x y i = s.1 then 1 else 0 := by
  rw [Family.active,card_filter,Fintype.sum_option,Fintype.sum_prod_type]
  rw [ite_eq_left (show (deck s).left none x ∧ (deck s).right none y from ⟨trivial,trivial⟩)]
  congr 1; apply sum_congr rfl; intro i _
  rw [sum_eq_single (x i)]
  · apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    exact propext (and_iff_right (show (deck s).left (some (i,x i)) x from rfl))
  · intro w _ h; exact ite_eq_right fun e => h (Eq.symm e.1)
  · simp

theorem legal (s : Seed n) : (deck s).Legal (2^n+1) := by
  constructor
  · intro x y; rw [count,add_comm, sum_boole]; simp only [Nat.cast_id]
    exact Nat.add_le_add_right ((card_le_univ _).trans (by simp [Row])) _
  · exact fun _ _ _ _ => lt_irrefl _
  · exact fun _ _ _ _ _ _ h => lt_or_gt_of_ne (inj.ne h)
  · exact fun _ _ _ _ _ _ _ _ => lt_trans
  · exact fun x y => (least _ x y).1
  · exact fun x y i h => not_lt.mpr ((least _ x y).2 i h)

theorem output (s : Seed n) (x y : Share n) :
    (deck s).label ((deck s).first x y) ∈ missing n x y ↔ ¬(s.1 ∈ values x y ∧ s.2 ∈ values x y) := by
  have p : first s.1 x y = none ↔ s.1 ∉ values x y := by
    constructor
    · intro h m
      obtain ⟨i,_,eq⟩ := mem_image.mp m
      have k := (least s.1 x y).2 (some (i,x i)) (mem_filter.mpr ⟨mem_univ _,rfl,eq⟩)
      rw [h] at k; exact (Fintype.equivFin _ (i,x i)).isLt.not_ge k
    · intro h; have e := (least s.1 x y).1
      cases q : first s.1 x y with
      | none => rfl
      | some t =>
        rw [q] at e; obtain ⟨l,r⟩ := (mem_filter.mp e).2
        apply (h _).elim; refine mem_image.mpr ⟨t.1,mem_univ _,?_⟩
        unfold hit; rw [show x t.1 = t.2 from l]; exact r
  change label s (first s.1 x y) ∈ _ ↔ _
  rw [absent]; cases e : first s.1 x y with
  | none => simp [label,p.mp e]
  | some t =>
    have a : s.1 ∈ values x y := by
      by_contra z; have h := p.mpr z; rw [e] at h; contradiction
    simp [label,a]

def prob (n : ℕ) := (Fintype.card (Seed n):ℝ)⁻¹

theorem card : Fintype.card (Word n) = 2*2^n := by simp [Word,pow_succ,mul_comm]

theorem mass : ∑ _s : Seed n,prob n = 1 := by
  rw [sum_const,nsmul_eq_mul,card_univ,prob,mul_inv_cancel₀ (by positivity)]

theorem joint (x y : Share n) : ∑ s : Seed n,prob n *
    (if s.1 ∈ values x y ∧ s.2 ∈ values x y then 1 else 0) ≤ 1/4 := by
  let R := values x y
  have l : (R.card:ℝ) ≤ 2^n := by exact_mod_cast (show R.card ≤ 2^n from card_image_le.trans (by simp [Row]))
  rw [← mul_sum,sum_boole,show (univ.filter (fun s : Seed n => s.1 ∈ R ∧ s.2 ∈ R)) = R ×ˢ R by ext; simp,
    card_product,prob,Fintype.card_prod,card]
  push_cast; rw [inv_mul_le_iff₀ (by positivity)]; nlinarith

def order (n : ℕ) : Scheme (Share n) (Share n) (Word n) (Record n) (Seed n) (missing n) (2^n+1) (3/4) where
  draw _ := prob n
  nonneg _ := by unfold prob; positivity
  mass := mass
  deck := deck
  legal := legal
  success x y := by
    have q (s : Seed n) [Decidable ((deck s).label ((deck s).first x y) ∈ missing n x y)] :
        (if (deck s).label ((deck s).first x y) ∈ missing n x y then (1:ℝ) else 0) =
        1-(if s.1 ∈ values x y ∧ s.2 ∈ values x y then 1 else 0) := by
      by_cases a : s.1 ∈ values x y ∧ s.2 ∈ values x y
      · rw [ite_eq_right (mt (output s x y).mp (not_not.mpr a)),ite_eq_left a]; norm_num
      · rw [ite_eq_left ((output s x y).mpr a),ite_eq_right a]; norm_num
    simp only [q,mul_sub,mul_one,sum_sub_distrib,mass]; linarith [joint x y]

theorem expected (x y : Share n) :
    ∑ s : Seed n,(order n).draw s * (((order n).deck s).active x y).card = 3/2 := by
  change ∑ s : Seed n,prob n * (((deck s).active x y).card:ℝ) = _
  simp only [count,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_add,mul_one,
    sum_add_distrib,mass]
  rw [← mul_sum,Fintype.sum_prod_type]
  rw [show (∑ z : Word n,∑ _ : Word n,∑ i,if hit x y i=z then (1:ℝ) else 0) =
      (Fintype.card (Word n):ℝ)*2^n by
        simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
        rw [sum_comm]; simp [Row]]
  rw [prob,Fintype.card_prod,card]; push_cast; field_simp; ring

theorem two_proposals (n : ℕ) :
    Fintype.card (Record n) = 2*(2^n)^2+1 ∧
    ∃ D : Scheme (Share n) (Share n) (Word n) (Record n) (Seed n) (missing n) (2^n+1) (3/4),
      ∀ x y,∑ s,D.draw s * ((D.deck s).active x y).card = 3/2 := by
  exact ⟨by unfold Record Row; rw [Fintype.card_option,Fintype.card_prod,card,Fintype.card_fin]; ring,order n,expected⟩

#print axioms two_proposals
end
end Overlap.Proposals
