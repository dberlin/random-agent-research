module

public import DenseHCObserve

@[expose] public section

namespace DenseHC.Factor.Profile
open Finset
open scoped Classical

variable {V I B : Type} [Fintype V] {p q : Labels V I} {b L : ℕ}

def Probe (p : Labels V I) (a : I) (j : Fin (2*b+1)) := j.val + cols p a ≤ b + rows p a

theorem defect_bounds [Fintype I] (h : Imbalance p b) (a : I) :
    rows p a ≤ cols p a + b ∧ cols p a ≤ rows p a + b := by
  have pos := h {a}
  have neg := h (univ.erase a)
  simp only [mem_singleton] at pos
  simp only [mem_erase,mem_univ,and_true] at neg
  have complement : ∀ f : V → I,
      (univ.filter fun i => f i = a).card + (univ.filter fun i => f i ≠ a).card = Fintype.card V := by
    intro f
    have h := size_partition (fun _ : V => True) (fun i => f i = a)
    simp only [true_and,size_all,Nat.card_eq_fintype_card] at h
    rw [size_nat,size_nat,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype,Fintype.card_subtype] at h
    exact_mod_cast h
  unfold rows cols Labels.X Labels.Y
  have r := complement p.row
  have c := complement p.col
  omega

theorem probe_defect [Fintype I] (hp : Imbalance p b) (hq : Imbalance q b)
    (same : ∀ a j, Probe (b := b) p a j ↔ Probe q a j) : SameDefect p q := by
  intro a
  obtain ⟨up,down⟩ := defect_bounds hp a
  obtain ⟨uq,downq⟩ := defect_bounds hq a
  have e : rows p a + cols q a = rows q a + cols p a := by
    let i : Fin (2*b+1) := ⟨b + rows p a - cols p a,by omega⟩
    let j : Fin (2*b+1) := ⟨b + rows q a - cols q a,by omega⟩
    have h := same a i
    have k := same a j
    unfold Probe at h k
    dsimp only [i,j] at h k
    omega
  rw [sub_eq_sub_iff_add_eq_add,size_filter,size_filter,size_filter,size_filter]
  exact_mod_cast e

abbrev Features (I B : Type) (b L : ℕ) :=
  (I × Fin (2*b+1)) ⊕ (I × I) ⊕ (Color I B × Fin (2*L+2))

noncomputable def features (G : DGraph V) (p : Labels V I) (Z : B → V → Prop) (b L : ℕ) :
    Features I B b L → Bool
  | .inl (a,j) => decide (Probe (b := b) p a j)
  | .inr (.inl t) => decide (openType G p Z t)
  | .inr (.inr (c,i)) => decide (i.val ≤ (univ.filter fun v => color G p Z v = c).card)

private theorem clipped {P Q : V → Prop} {a b : DecidablePred P} {c d : DecidablePred Q} {m : ℕ}
    (h : min (@Finset.filter V P a univ).card m = min (@Finset.filter V Q c univ).card m) :
    min (@Finset.filter V P b univ).card m = min (@Finset.filter V Q d univ).card m := by
  rw [Subsingleton.elim b a,Subsingleton.elim d c]
  exact h

variable [Fintype I] [Nontrivial V] {G H : DGraph V} {Y Z : B → V → Prop} {K : ℕ}

theorem determine (pack : Packed H q Y L) (legal : Legal false H)
    (hp : Imbalance p b) (hq : Imbalance q b) (hk : Fintype.card I ≤ K)
    (le : budget K b ≤ L) (fit : L < Fintype.card V)
    (eq : features G p Z b L = features H q Y b L) (tour : Hamiltonian (virtual G p)) :
    Hamiltonian (virtual H q) := by
  have same : Same (color G p Z) (color H q Y) L := by
    intro c
    let A := (univ.filter fun v => color G p Z v = c).card
    let B' := (univ.filter fun v => color H q Y v = c).card
    have h : ∀ i : ℕ, i ≤ 2*L+1 → (i ≤ A ↔ i ≤ B') := by
      intro i hi
      have e := congrFun eq (Sum.inr (Sum.inr (c,⟨i,by omega⟩)))
      change decide (i ≤ A) = decide (i ≤ B') at e
      exact decide_eq_true_iff.symm.trans ((congrArg (· = true) e).to_iff.trans decide_eq_true_iff)
    suffices cmp : min A (2*L+1) = min B' (2*L+1) from clipped cmp
    have u := h (min A (2*L+1)) (min_le_right _ _)
    have v := h (min B' (2*L+1)) (min_le_right _ _)
    omega
  have openEq : ∀ t, openType G p Z t → openType H q Y t := by
    intro t
    have e := congrFun eq (Sum.inr (Sum.inl t))
    have iff : openType G p Z t ↔ openType H q Y t := by simpa [features] using e
    exact iff.mp
  have sd := probe_defect hp hq (fun a j => by
    simpa [features] using congrFun eq (Sum.inl (a,j)))
  exact pack.complete legal same sd openEq hk hp le fit tour

/-- A truth table over a fixed number of bits. The existence definition is
used to specify its bits nonuniformly, never to run a graph test at input time. -/
noncomputable def accepts (V : Type) [Fintype V] (I B : Type) (b L : ℕ)
    (x : Features I B b L → Bool) : Prop :=
  ∃ (G : DGraph V) (p : Labels V I) (Z : B → V → Prop),
    Imbalance p b ∧ features G p Z b L = x ∧ Hamiltonian (virtual G p)

theorem accepts_iff (pack : Packed G p Z L) (legal : Legal false G) (hp : Imbalance p b)
    (hk : Fintype.card I ≤ K) (le : budget K b ≤ L) (fit : L < Fintype.card V) :
    accepts V I B b L (features G p Z b L) ↔ Hamiltonian (virtual G p) := by
  refine ⟨?_,fun tour => ⟨G,p,Z,hp,rfl,tour⟩⟩
  rintro ⟨H,q,Y,hq,eq,tour⟩
  exact determine pack legal hq hp hk le fit eq tour

end DenseHC.Factor.Profile
