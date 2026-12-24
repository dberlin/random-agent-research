module

public import OriginArea

@[expose] public section

namespace GeodesicConsensus.OriginBoard
open Finset

/-- A four-set in the chart of a fixed centre: removed rows, inserted columns. -/
abbrev Point := Finset (Fin 4) × Finset (Fin 4)

def Close (p q : Point) := (q.1 \ p.1).card + (p.2 \ q.2).card ≤ 2

structure Chart (F : Finset Point) : Prop where
  weight : ∀ p ∈ F, p.1.card = p.2.card
  radius : ∀ p ∈ F, p.1.card ≤ 2
  close : ∀ p ∈ F, ∀ q ∈ F, Close p q

def one (x y : Fin 4) : Point := ({x},{y})

def two (i j : Fin 3) (u v : Bool) : Point := ((sides i u)ᶜ,(sides j v)ᶜ)

def doubles (F : Finset Point) : Board := fun i j u v => decide (two i j u v ∈ F)

def missing (F : Finset Point) (x : Fin 4) := univ.filter fun y => one x y ∉ F

private lemma pair_card (i : Fin 3) (u : Bool) : (sides i u).card = 2 := by
  have h : ∀ i u, (sides i u).card = 2 := by decide
  exact h i u

private lemma across (i : Fin 3) (u : Bool) : (sides i u)ᶜ = sides i (!u) := by
  have h : ∀ i u, (sides i u)ᶜ = sides i (!u) := by decide
  exact h i u

private lemma code_unique {i j : Fin 3} {u v : Bool} (eq : sides i u = sides j v) :
    i = j ∧ u = v := by
  have h : ∀ i j u v, sides i u = sides j v → i = j ∧ u = v := by decide
  exact h i j u v eq

private lemma pair_code {s : Finset (Fin 4)} (size : s.card = 2) : ∃ i u, s = (sides i u)ᶜ := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp size
  have h : ∀ a b : Fin 4, a ≠ b → ∃ i u, ({a,b} : Finset (Fin 4)) = (sides i u)ᶜ := by decide
  rw [eq]; exact h a b ne

private lemma full_diff (i : Fin 3) (u : Bool) :
    ((sides i (!u))ᶜ \ (sides i u)ᶜ).card = 2 := by
  rw [across,across,Bool.not_not,← across i u]
  simpa using pair_card i u

private lemma zero_diff {i j : Fin 3} {u v : Bool}
    (zero : ((sides i u)ᶜ \ (sides j v)ᶜ).card = 0) : i = j ∧ u = v := by
  have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
  have e := eq_of_subset_of_card_le sub (by rw [across,across,pair_card,pair_card])
  exact code_unique (compl_injective e)

variable {F : Finset Point}

lemma Chart.blocks (h : Chart F) : Compatible (doubles F) := by
  constructor
  · intro i j k u v w a b
    have d := h.close _ (of_decide_eq_true a) _ (of_decide_eq_true b)
    change ((sides i (!u))ᶜ \ (sides i u)ᶜ).card + ((sides j v)ᶜ \ (sides k w)ᶜ).card ≤ 2 at d
    rw [full_diff] at d
    exact zero_diff (by omega)
  · intro i k j u w v a b
    have d := h.close _ (of_decide_eq_true b) _ (of_decide_eq_true a)
    change ((sides i u)ᶜ \ (sides k w)ᶜ).card + ((sides j (!v))ᶜ \ (sides j v)ᶜ).card ≤ 2 at d
    rw [full_diff] at d
    exact zero_diff (by omega)

lemma Chart.covers (h : Chart F) : Covered (doubles F) (missing F) := by
  intro i j u v a x hx y hy
  refine mem_filter.mpr ⟨mem_univ _,fun hit => ?_⟩
  have d := h.close _ hit _ (of_decide_eq_true a)
  change ((sides i u)ᶜ \ {x}).card + (({y} : Finset (Fin 4)) \ (sides j v)ᶜ).card ≤ 2 at d
  have r : (sides i u)ᶜ \ {x} = (sides i u)ᶜ := by
    ext z; by_cases e : z = x <;> simp [e,hx]
  have c : ({y} : Finset (Fin 4)) \ (sides j v)ᶜ = {y} := by
    ext z; by_cases e : z = y <;> simp [e,hy]
  rw [r,c,across,pair_card,card_singleton] at d
  omega

private def present (F : Finset Point) (p : Point) := if p ∈ F then 1 else 0

private lemma singleton_sum (F : Finset Point) :
    ∑ x, ∑ y, present F (one x y) = singles (missing F) := by
  unfold singles
  apply sum_congr rfl; intro x _
  have e (y) : present F (one x y) + (if one x y ∉ F then 1 else 0) = 1 := by
    unfold present; split_ifs <;> simp_all
  have d := sum_congr (s₁ := univ) rfl (fun y _ => e y)
  rw [sum_add_distrib,← sum_filter] at d
  simp only [sum_const, nsmul_eq_mul, mul_one,card_univ,Fintype.card_fin] at d
  have total : (∑ y, present F (one x y)) + (missing F x).card = 4 := by simpa [missing] using d
  omega

private lemma double_sum (F : Finset Point) : ∑ i, ∑ j, ∑ u, ∑ v, present F (two i j u v) =
    ∑ i, ∑ j, count (doubles F) i j := by
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  have e (u v) : present F (two i j u v) = (doubles F i j u v).toNat := by
    simp [present,doubles,Bool.toNat]
  simp only [e,Fintype.sum_bool,count]; omega

private lemma mark (F : Finset Point) (p : Point) :
    present F p = ∑ q ∈ F, if q = p then 1 else 0 := by simp [present]

/-- Count by the actual chart rather than assuming that the encoding covers
all points. Neither the centre nor any of its neighbours need be present. -/
theorem Chart.bound (h : Chart F) : F.card ≤ 17 := by
  have b := isolated h.blocks h.covers
  rw [← singleton_sum,← double_sum] at b
  have z : present F (∅,∅) ≤ 1 := by unfold present; split <;> decide
  refine le_trans ?_ ((Nat.add_le_add_right (Nat.add_le_add_right z _) _).trans b)
  simp only [mark]
  let e (q p : Point) : ℕ := if q = p then 1 else 0
  have swap {A : Type} [Fintype A] (f : A → Point → ℕ) :
      (∑ x, ∑ q ∈ F, f x q) = ∑ q ∈ F, ∑ x, f x q := sum_comm
  simp only [swap,← sum_add_distrib]
  conv_lhs => rw [card_eq_sum_ones]
  apply sum_le_sum; intro q hq
  have basic {A : Type} [Fintype A] (x : A) (f : A → ℕ) : f x ≤ ∑ y, f y :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
  have rad := h.radius q hq
  have wt := h.weight q hq
  rcases (show q.1.card = 0 ∨ q.1.card = 1 ∨ q.1.card = 2 by omega) with a|a|a
  · have q0 : q = (∅,∅) := Prod.ext (card_eq_zero.mp a) (card_eq_zero.mp (wt.symm.trans a))
    simp [q0]; omega
  · obtain ⟨x,hx⟩ := card_eq_one.mp a
    obtain ⟨y,hy⟩ := card_eq_one.mp (wt.symm.trans a)
    have v : q = one x y := Prod.ext hx hy
    have t := (basic y (fun j => e q (one x j))).trans (basic x (fun i => ∑ j, e q (one i j)))
    rw [show e q (one x y) = 1 by simp [e,v]] at t
    exact t.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · obtain ⟨i,u,hx⟩ := pair_code a
    obtain ⟨j,v,hy⟩ := pair_code (wt.symm.trans a)
    have w : q = two i j u v := Prod.ext hx hy
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (basic i _); apply le_trans _ (basic j _)
    apply le_trans _ (basic u _); apply le_trans _ (basic v _)
    simp [w]

end GeodesicConsensus.OriginBoard
