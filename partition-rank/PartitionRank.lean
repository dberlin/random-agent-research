module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.Push

@[expose] public section
namespace PartitionRank.GraphWitness
open Classical

variable {I X E W : Type*}

def Valid (l r : E → I) (x : I → X) : Prop :=
  ∀ e, x (l e) ≠ x (r e)

def Admissible (l r : E → I) (A : I → Set X) : Prop :=
  ∀ e, Disjoint (A (l e)) (A (r e))

def Accepts (A : I → Set X) (x : I → X) : Prop :=
  ∀ i, x i ∈ A i

/-- Force the two endpoint bits per edge to accept the witness. Remembering the
old bits makes this encoding injective, even when nonadjacent roles coincide. -/
theorem card_le [Finite X] [Fintype E] [Fintype W]
    (l r : E → I) (f : W → I → X) (p : ℕ)
    (valid : ∀ w, Valid l r (f w))
    (cap : ∀ A : I → Set X, Admissible l r A →
      Fintype.card {w : W // Accepts A (f w)} ≤ p) :
    Fintype.card W ≤ 4 ^ Fintype.card E * p := by
  let := Fintype.ofFinite X
  let C := E → X → Bool
  let box (c : C) (i : I) : Set X := {x | ∀ e,
    (i = l e → c e x = false) ∧ (i = r e → c e x = true)}
  have hadm (c : C) : Admissible l r (box c) := by
    intro e
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Bool.false_ne_true (((hx e).1 rfl).symm.trans ((hy e).2 rfl))
  let fixBits (c : C) (w : W) : C := fun e x =>
    if x = f w (l e) then false else if x = f w (r e) then true else c e x
  have hit (c : C) (w : W) : Accepts (box (fixBits c w)) (f w) := by
    intro i e
    constructor
    · rintro rfl
      simp [fixBits]
    · rintro rfl
      simp [fixBits, (valid w e).symm]
  let Hits (c : C) := {w : W // Accepts (box c) (f w)}
  let encode : C × W → (Σ c : C, Hits c) × (E → Bool × Bool) := fun (c, w) =>
    (⟨fixBits c w, w, hit c w⟩, fun e => (c e (f w (l e)), c e (f w (r e))))
  have inj : Function.Injective encode := by
    rintro ⟨c, w⟩ ⟨d, v⟩ h
    have hw : w = v := congrArg (fun z => z.1.2.val) h
    subst v
    have hc : fixBits c w = fixBits d w := congrArg (fun z => z.1.1) h
    refine Prod.ext ?_ rfl
    funext e x
    have bits := congrArg (fun z => z.2 e) h
    by_cases hl : x = f w (l e)
    · subst x
      exact congrArg Prod.fst bits
    by_cases hr : x = f w (r e)
    · subst x
      exact congrArg Prod.snd bits
    simpa [fixBits, hl, hr] using congrFun (congrFun hc e) x
  have bound : Fintype.card (Σ c : C, Hits c) ≤ Fintype.card C * p := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _c : C, p := Finset.sum_le_sum fun c _ => cap (box c) (hadm c)
      _ = _ := by simp
  have count := Fintype.card_le_of_injective encode inj
  have bitsCard : Fintype.card (E → Bool × Bool) = 4 ^ Fintype.card E := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  rw [Fintype.card_prod, Fintype.card_prod, bitsCard] at count
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := C))
  exact count.trans ((Nat.mul_le_mul_right _ bound).trans_eq (by
    rw [Nat.mul_assoc, Nat.mul_comm p]))

end PartitionRank.GraphWitness

namespace PartitionRank
open Classical GraphWitness Finset

variable {I X E F : Type*} [Field F]

/-- The value depends only on the coordinates in the displayed set. -/
def On (S : Set I) (f : (I → X) → F) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

/-- A sum of at most n products across arbitrary proper bipartitions.
    Each product chooses its own two nonempty sides. -/
inductive Cost : ((I → X) → F) → ℕ → Prop where
  | zero : Cost 0 0
  | term {S : Set I} {f g : (I → X) → F} (left : S.Nonempty) (right : Sᶜ.Nonempty)
      (hf : On S f) (hg : On Sᶜ g) : Cost (fun x => f x * g x) 1
  | add {A B : (I → X) → F} {m n : ℕ} (ha : Cost A m) (hb : Cost B n) : Cost (A+B) (m+n)
  | mono {A : (I → X) → F} {m n : ℕ} (ha : Cost A m) (le : m ≤ n) : Cost A n

variable [Nontrivial I] {l r : E → I}

/-- Restore the specified entries hit by a finite set of role-label pairs.
    A hit on several roles is charged only at its first occurrence. -/
theorem restore (D : (I → X) → F) (s : Finset (I × X))
    (hit : ∀ x, Valid l r x → D x ≠ 0 → ∃ z ∈ s, x z.1 = z.2) :
    ∃ B, Cost B s.card ∧ ∀ x, Valid l r x → B x = D x := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨0, Cost.zero, fun x hx => ?_⟩
    by_contra h
    obtain ⟨_, hz, _⟩ := hit x hx (Ne.symm h)
    exact notMem_empty _ hz
  | @insert z s hn ih =>
    rcases z with ⟨i,a⟩
    let u (x : I → X) : F := if x i = a then 1 else 0
    let v (x : I → X) := D (Function.update x i a)
    let A (x : I → X) := u x * v x
    have ha : Cost A 1 := by
      obtain ⟨j,hj⟩ := exists_ne i
      refine Cost.term (S := {i}) (f := u) (g := v) ⟨i,rfl⟩ ⟨j,hj⟩ ?_ ?_
      · intro x y h
        simp only [u,h i rfl]
      · intro x y h
        apply congrArg D
        funext k
        by_cases e : k = i
        · subst k; simp
        · rw [Function.update_of_ne e, Function.update_of_ne e, h k e]
    have rest : ∀ x, Valid l r x → (D-A) x ≠ 0 → ∃ w ∈ s, x w.1 = w.2 := by
      intro x hx h
      have miss : x i ≠ a := by
        intro e
        apply h
        simp [A,u,v,← e]
      obtain ⟨w,hw,he⟩ := hit x hx (by simpa [A,u,miss] using h)
      exact ⟨w,(mem_insert.mp hw).resolve_left (by rintro rfl; exact miss he),he⟩
    obtain ⟨B,hb,eq⟩ := ih _ rest
    rw [card_insert_of_notMem hn]
    refine ⟨B+A,hb.add ha, fun x hx => ?_⟩
    rw [Pi.add_apply, eq x hx, Pi.sub_apply, sub_add_cancel]

/-- Only valid entries matter. The uniform bound is on the number of
    active rows per admissible box, not on the number of nonzero entries. -/
theorem completion [Fintype I] [Fintype E] [Fintype X]
    (T A : (I → X) → F) (i : I) (L : Finset X) {c p : ℕ} (ha : Cost A c)
    (cap : ∀ B : I → Set X, Admissible l r B → (∀ j a, a ∈ B j → a ∉ L) →
      Fintype.card {a : X // ∃ x, Accepts B x ∧ x i = a ∧ T x ≠ A x} ≤ p) :
    ∃ U, Cost U (c + (Fintype.card I * L.card + 4 ^ Fintype.card E * p)) ∧
      ∀ x, Valid l r x → U x = T x := by
  let W := {a : X // ∃ x, Valid l r x ∧ (∀ j, x j ∉ L) ∧ x i = a ∧ T x ≠ A x}
  choose f hf using fun a : W => a.property
  have count : Fintype.card W ≤ 4 ^ Fintype.card E * p := by
    apply card_le l r f p (fun w => (hf w).1)
    intro B hB
    let C : I → Set X := fun j => {a | a ∈ B j ∧ a ∉ L}
    have hc : Admissible l r C := fun e => (hB e).mono (fun _ h => h.1) (fun _ h => h.1)
    apply le_trans _ (cap C hc (fun _ _ h => h.2))
    let g : {w : W // Accepts B (f w)} → {a : X // ∃ x, Accepts C x ∧ x i = a ∧ T x ≠ A x} :=
      fun w => ⟨w.val.val,f w.val,fun j => ⟨w.property j,(hf w.val).2.1 j⟩,(hf w.val).2.2⟩
    apply Fintype.card_le_of_injective g
    intro u v h
    have e := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext e)
  let s := (univ ×ˢ L) ∪ (univ.image fun w : W => (i,w.val))
  have size : s.card ≤ Fintype.card I * L.card + 4 ^ Fintype.card E * p := by
    apply (card_union_le _ _).trans
    rw [card_product,card_univ]
    exact Nat.add_le_add_left (card_image_le.trans ((card_univ (α := W)).le.trans count)) _
  have hit : ∀ x, Valid l r x → (T-A) x ≠ 0 → ∃ z ∈ s, x z.1 = z.2 := by
    intro x hx h
    by_cases e : ∀ j, x j ∉ L
    · let w : W := ⟨x i,x,hx,e,rfl,sub_ne_zero.mp h⟩
      exact ⟨(i,x i),mem_union_right _ (mem_image.mpr ⟨w,mem_univ _,rfl⟩),rfl⟩
    · push Not at e
      obtain ⟨j,hj⟩ := e
      exact ⟨(j,x j),mem_union_left _ (mem_product.mpr ⟨mem_univ _,hj⟩),rfl⟩
  obtain ⟨B,hb,eq⟩ := restore (T-A) s hit
  refine ⟨A+B,ha.add (hb.mono size),fun x hx => ?_⟩
  rw [Pi.add_apply,eq x hx,Pi.sub_apply,add_sub_cancel]

end PartitionRank
