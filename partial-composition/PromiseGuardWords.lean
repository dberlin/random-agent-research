module

public import PromiseGuardPhysical

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

variable {I : Type} [Fintype I] {d : ℕ} {K : Wire J I → Type}

def Frame.bits (F : Frame J I A d) (a : A) : Cube (Wire J I) :=
  Sum.elim (fun p => F.main p.1 a p.2) (F.aux a)

def Frame.only (F : Frame J I A d) := Unbounded.PromiseCode.outer F.bits F.label

variable [Nonempty I] [∀ i, Nonempty (J i)]

/-- One coherent main class and the auxiliary class certify that no pair
of legal words differs at just one wire. -/
lemma Frame.separated (F : Frame J I A d) (i : G) (nz : 0 < F.B*F.v i)
    (j : Wire J I) {a b : A} (agree : ∀ l, l ≠ j → F.bits a l = F.bits b l) : a=b := by
  by_contra neq
  cases j with
  | inl p =>
    have h : F.aux a = F.aux b := funext fun t => agree (.inr t) (by simp)
    have e := F.aux_coh a b neq
    have same : word F.aux a = word F.aux b := by funext t; simp [word,h]
    rw [same,diagonal,abs_one] at e
    norm_num at e
  | inr p =>
    have h : F.main i a = F.main i b := funext fun t => agree (.inl ⟨i,t⟩) (by simp)
    have e := F.main_coh i a b neq
    have same : word (F.main i) a = word (F.main i) b := by funext t; simp [word,h]
    rw [same,diagonal,abs_one] at e
    have z : (0:ℝ) < F.B * (F.v i:ℝ) := by exact_mod_cast nz
    exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (by linarith : -((F.B:ℝ)*F.v i)/4 < 0)).not_ge e

lemma Frame.complete_of_wildcard (F : Frame J I A d) (i : G) (nz : 0 < F.B*F.v i)
    (g : ∀ j, Promise (Cube (K j))) (x : Blocks K) (b : Bool)
    (h : ∀ y, agrees g x y → F.only y = some b) : ∃ y, complete g x y := by
  have known (j : Wire J I) : ∃ s, g j (x j) = some s := by
    by_contra! missing
    let z := fun (s : Bool) l => if l=j then s else (g l (x l)).getD false
    have ok (s) : agrees g x (z s) := by
      intro l v e
      have ne : l ≠ j := by intro eq; subst l; exact missing v e
      simp [z,ne,e]
    obtain ⟨a,ha,_⟩ := legal_outer (h _ (ok true))
    obtain ⟨c,hc,_⟩ := legal_outer (h _ (ok false))
    change F.bits a = z true at ha
    change F.bits c = z false at hc
    have eq := F.separated i nz j (a:=a) (b:=c) (fun l ne => by rw [ha,hc]; simp [z,ne])
    subst c
    have conflict := congrFun (ha.symm.trans hc) j
    simp [z] at conflict
  choose y h using known
  exact ⟨y,h⟩

theorem Frame.wildcard_eq (F : Frame J I A d) (i : G) (nz : 0 < F.B*F.v i)
    (g : ∀ j, Promise (Cube (K j))) : wildcard F.only g = composition F.only g := by
  funext x
  cases e : wildcard F.only g x with
  | none =>
    cases c : composition F.only g x with
    | none => rfl
    | some b =>
      have := composition_le_wildcard F.only g x b c
      rw [e] at this
      contradiction
  | some b =>
    unfold wildcard at e
    split at e
    · rename_i h
      obtain rfl := Option.some.inj e
      have full := F.complete_of_wildcard i nz g x _ h.choose_spec
      rw [composition,dite_eq_left full]
      exact (h.choose_spec _ (fun j v u => Option.some.inj ((full.choose_spec j).symm.trans u))).symm
    contradiction

end PartialComposition.PromiseGuard
