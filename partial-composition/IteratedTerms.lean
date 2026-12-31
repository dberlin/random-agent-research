module

public import IteratedSigned
public import IteratedDegree

@[expose] public section
noncomputable section
namespace PartialComposition.Iterated
open Pattern Finset
open scoped Classical
variable {I : Type} {f : Promise (Cube I)} {m w h : ℕ}

/-- The number of vertices of the certificate tree, including its root. -/
def nodes (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => 1+nodes w h*w

private lemma root_list (a : Listed f m w) : Listed (tree f 0) m w := by
  obtain ⟨T,J,ft,fj,k,v,c,hm,hw,h⟩ := a
  exact ⟨T,J,ft,fj,fun t j _ => k t j,v,c,hm,hw,fun x b e => h (fun i => x (fun _ => i)) b e⟩

variable [Fintype I]

/-- Port orders, repeated literals and the colors on every expanded child
    are retained. Inconsistent choices cannot fire on a legal input. -/
private lemma join_list {p q : ℕ} (a : Listed f m w) (g : Listed (tree f h) p q) :
    Listed (tree f (h+1)) (m*p^w) (q*w) := by
  obtain ⟨T,J,ft,fj,k,v,c,hm,hw,outer⟩ := a
  obtain ⟨U,K,fu,fk,l,z,d,hp,hq,inner⟩ := g
  let S := {t : T × (J → U) // ∀ j, d (t.2 j) = v t.1 j}
  let key (t : S) (p : K × J) : Fin (h+2) → I :=
    Fin.cons (k t.val.1 p.2) (l (t.val.2 p.2) p.1)
  let value := fun (t : S) (p : K × J) => z (t.val.2 p.2) p.1
  refine ⟨S,K × J,inferInstance,inferInstance,key,value,fun t => c t.val.1,?_,?_,?_⟩
  · have le : Fintype.card S ≤ Fintype.card (T × (J → U)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_prod,Fintype.card_fun,hw] at le
    exact le.trans (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp _))
  · rw [Fintype.card_prod,hq,hw]
  intro x b e
  obtain ⟨y,fy,gy⟩ := legal.mp e
  obtain ⟨t,hit,color,only⟩ := outer y b fy
  choose u fires colors unique using fun i => inner _ _ (gy i)
  refine ⟨⟨(t,fun j => u (k t j)),fun j => (colors _).trans (hit j)⟩,
    fun p => fires _ _,color,?_⟩
  rintro ⟨⟨s,r⟩,ok⟩ live
  have eq (j) : r j = u (k s j) := unique _ _ fun i => live (i,j)
  have hs : s = t := only s fun j => (colors _).symm.trans ((congrArg d (eq j)).symm.trans (ok j))
  subst s
  exact Subtype.ext (Prod.ext rfl (funext eq))

theorem expand (a : Listed f m w) (h : ℕ) :
    Listed (tree f h) (m^nodes w h) (w^(h+1)) := by
  induction h with
  | zero => simpa only [nodes,zero_add,pow_one] using root_list a
  | succ h ih =>
    rw [nodes,pow_add,pow_one,pow_mul,pow_succ w]
    exact join_list a ih

end PartialComposition.Iterated
