module

public import MultiAnchorUpper

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix

variable {I W F : Type*} {n : I → ℕ} [Field F] [Fintype W] [DecidableEq W]

def swap (z : I → Bool) : Equiv.Perm (Cell n) where
  toFun p := (fun i => if z i then p.2 i else p.1 i,fun i => if z i then p.1 i else p.2 i)
  invFun p := (fun i => if z i then p.2 i else p.1 i,fun i => if z i then p.1 i else p.2 i)
  left_inv p := by apply Prod.ext <;> funext i <;> cases e : z i <;> simp [e]
  right_inv p := by apply Prod.ext <;> funext i <;> cases e : z i <;> simp [e]

def flat (T : Tensor n W F) (z : I → Bool) : Matrix (Tuple n × W) (Tuple n × W) F :=
  Matrix.of fun x y => T (swap z (x.1,y.1)) x.2 y.2

def endpoints (z : I → Bool) (b : Bool) (x : Tuple n) : Cell n :=
  (fun i => if z i = b then x i else none,fun i => if z i = b then none else x i)

section
variable [DecidableEq I]

theorem split_endpoints {T : Tensor n W F} (h : Splits T) (z : I → Bool) (p : Cell n)
    (ok : clear (swap z p)) (s : Finset I) (B : Frame W F) (f : ∀ i, W → Fin (n i) → F)
    (d : ∀ i, ∀ x y, Side (z := fun j => decide ((swap z p).1 i = some j)) true x →
      Side (fun j => decide ((swap z p).1 i = some j)) false y →
      axis T i x y = B.op (fun l => value (f i) x l * value (f i) y l)) :
    T (place s (swap z p)) = T (place s (endpoints z false p.1)) * T (place s (endpoints z true p.2)) := by
  let cut : Cut n := fun i j => decide ((swap z p).1 i = some j)
  have eq (q : Cell n) (hq : insideBox cut q) : T (place s q) =
      B.op (fun l => ∏ i ∈ s, value (f i) (q.1 i) l * value (f i) (q.2 i) l) := by
    induction s using Finset.induction_on with
    | empty => simp [place,show T (fun _ => none,fun _ => none) = 1 from h.1,Frame.one]
    | insert i s hi ih =>
      rw [h.2 s i hi q (inside_clear hq),ih,d i _ _ (hq i).1 (hq i).2,← Frame.mul]
      simp [prod_insert hi]
  have good : insideBox cut (swap z p) := by
    intro i
    have o := ok i
    cases e : (swap z p).1 i <;> cases e' : (swap z p).2 i <;>
      simp [cut,Side,e,e',Spec] at o ⊢
    exact o
  have l : insideBox cut (endpoints z false p.1) := by
    intro i; have a := good i
    cases e : z i <;> simp [swap,e,endpoints] at a ⊢
    · exact ⟨a.1,trivial⟩
    · exact ⟨trivial,a.2⟩
  have r : insideBox cut (endpoints z true p.2) := by
    intro i; have a := good i
    cases e : z i <;> simp [swap,e,endpoints] at a ⊢
    · exact ⟨trivial,a.2⟩
    · exact ⟨a.1,trivial⟩
  rw [eq _ good,eq _ l,eq _ r,← Frame.mul]
  congr 1; funext u; rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  cases e : z i <;> simp [endpoints,swap,e,value,mul_comm]

end

variable [Fintype I]
theorem anchor_flat {T : Tensor n W F} (h : Full T) {U : Tensor n W F}
    (e : ∀ p, clear p → U p = T p) (z : I → Bool) : Fintype.card W ≤ (flat U z).rank := by
  let f : W → Tuple n × W := fun u => (fun _ => none,u)
  have eq : (flat U z).submatrix f f = T (base n) := by
    rw [← e _ (show clear (base n) from fun _ => trivial)]
    ext u v; simp [f,flat,swap,base]
  have b := rank_submatrix_le (flat U z) f f
  rwa [eq,rank_of_det_ne_zero h.1] at b

theorem separate {T : Tensor n W F} (h : Full T) (z : I → Bool) :
    ∃ U : Tensor n W F, (∀ p, clear p → U p = T p) ∧ (flat U z).rank = Fintype.card W := by
  obtain ⟨V,A,e,split,ready⟩ := normalized h
  let U : Tensor n W F := fun p => V (endpoints z false ((swap z).symm p).1) *
    V (endpoints z true ((swap z).symm p).2) * A
  have ok (p) (hp : clear p) : U p = T p := by
    let q := (swap z).symm p
    have hp' : clear (swap z q) := by simpa [q]
    obtain ⟨B,S,_,d⟩ := ready (fun i j => decide ((swap z q).1 i = some j))
    choose f hf using fun i => d i (mem_univ i)
    have t := split_endpoints split z q hp' univ B f hf
    simp only [place,mem_univ,↓reduceIte,Prod.mk.eta,q,Equiv.apply_symm_apply] at t
    rw [e]; exact congrArg (· * A) t.symm
  refine ⟨U,ok,le_antisymm ?_ (anchor_flat h ok z)⟩
  let L : Matrix (Tuple n × W) W F := of fun x => V (endpoints z false x.1) x.2
  let R : Matrix W (Tuple n × W) F := of fun k y => (V (endpoints z true y.1) * A) k y.2
  have prod : flat U z = L * R := by
    ext x y; simp only [flat,of_apply,U,Equiv.symm_apply_apply,Matrix.mul_assoc]; rfl
  rw [prod]; exact (rank_mul_le_left L R).trans (rank_le_card_width L)

end Anchor.Multi
end
