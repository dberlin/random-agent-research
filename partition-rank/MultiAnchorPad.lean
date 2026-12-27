module

public import MultiAnchorBlock

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {I W : Type} {F : Type*} [Field F] {n m : I → ℕ} {t r c : ℕ}

variable (h : ∀ i, n i ≤ m i)

def widen (i : I) : Option (Fin (n i)) → Option (Fin (m i)) := Option.map (Fin.castLE (h i))

theorem inject (i : I) : Function.Injective (widen h i) := by
  intro a b e
  cases a <;> cases b <;> simp [widen] at e ⊢
  exact e

def liftCell (p : Cell n) : Cell m := (fun i => widen h i (p.1 i),fun i => widen h i (p.2 i))

theorem lift_inj : Function.Injective (liftCell h) := by
  intro p q e
  exact Prod.ext (funext fun i => inject h i (congrArg (fun x : Cell m => x.1 i) e))
    (funext fun i => inject h i (congrArg (fun x : Cell m => x.2 i) e))

def pad (T : Tensor n W F) : Tensor m W F := Function.extend (liftCell h) T 0

theorem pad_at (T : Tensor n W F) (p : Cell n) : pad h T (liftCell h p) = T p :=
  (lift_inj h).extend_apply _ _ _

variable [Fintype I]

theorem pad_words {R : Cell n → Prop} {R' : Cell m → Prop} {T : Tensor n W F}
    (words : Presents T R t) (ok : ∀ p, R' (liftCell h p) → R p) : Presents (pad h T) R' t := by
  obtain ⟨w,hw⟩ := words
  let ext (a : Factors n F) : Factors m F := fun i => Function.extend (widen h i) (a i) 0
  have yes (a : Factors n F) (i) (x) : ext a i (widen h i x) = a i x := (inject h i).extend_apply _ _ _
  have no (a : Factors n F) (i) (x) (bad : ¬ ∃ y, widen h i y = x) : ext a i x = 0 := by
    simp [ext,bad]
  refine ⟨fun l => {w l with a := ext (w l).a,b := ext (w l).b},?_⟩
  intro q hq u v
  by_cases e : ∃ p, liftCell h p = q
  · obtain ⟨p,rfl⟩ := e
    rw [pad_at,hw p (ok p hq)]
    simp only [Term.eval,liftCell,yes]
  have bad : ¬ ∀ i, (∃ x, widen h i x = q.1 i) ∧ (∃ y, widen h i y = q.2 i) := by
    intro all
    choose x ex using fun i => (all i).1
    choose y ey using fun i => (all i).2
    exact e ⟨(x,y),Prod.ext (funext ex) (funext ey)⟩
  obtain ⟨i,hi⟩ := not_forall.mp bad
  rw [show pad h T q = 0 by simp [pad,Function.extend,e]]
  symm; apply sum_eq_zero; intro l _
  simp only [Term.eval]
  rw [prod_eq_zero (mem_univ i) ?_,zero_mul,zero_mul]
  rcases not_and_or.mp hi with a|b
  · rw [no _ _ _ a,zero_mul]
  · rw [no _ _ _ b,mul_zero]

def liftRow (x : Row n) : Row m := fun i => Sum.map (Fin.castLE (h i)) id (x i)

theorem weight_lift (x y : Row n) (p : Cell n) :
    weight (R := F) (liftRow h x) (liftRow h y) (liftCell h p) = weight x y p := by
  have eq (i : I) (a : Label (n i)) (b) (j : Option (Fin (n i))) :
      pick (R := F) (Sum.map (Fin.castLE (h i)) id a) (tag b (widen h i j)) = pick a (tag b j) := by
    cases a <;> cases j <;> simp [pick,tag,widen]
  apply prod_congr rfl; intro i _; simp only [kernel,liftRow,liftCell,eq]

include h in
theorem Block.pad (b : Block F n r c) : Block F m r c := by
  obtain ⟨W,J,fW,dW,fJ,dJ,T,pos,w,j,one,box,price,D,inv⟩ := b
  let pos' (j : J) := (liftRow h (pos j).1,(pos j).2)
  refine ⟨W,J,fW,dW,fJ,dJ,Multi.pad h T,pos',w,j,(pad_at h T (base n)).trans one,?_,?_,D,?_⟩
  · rw [boxes_iff] at box ⊢
    intro z
    apply pad_words h (box (fun i a => z i (Fin.castLE (h i) a)))
    intro p hp i
    have := hp i
    unfold liftCell at this
    cases ex : p.1 i <;> cases ey : p.2 i <;> simp [ex,ey,widen,Side] at this ⊢
    all_goals exact this
  · apply pad_words h price
    intro p hp i
    have := hp i
    unfold liftCell at this
    cases ex : p.1 i <;> cases ey : p.2 i <;> simp [ex,ey,widen,Spec] at this ⊢
    exact this
  · suffices minor pos' (Multi.pad h T) = minor pos T by rw [this,inv]
    ext i j; rw [minor_entry,minor_entry]; symm
    apply Fintype.sum_of_injective _ (lift_inj h)
    · intro q hq; simp [Multi.pad,Function.extend,show ¬∃ p, liftCell h p = q from hq]
    · intro p; simp only [pos',pad_at,weight_lift]

end Anchor.Multi
end
