module
public import PrimaryStepTools
public import TwoListGuardPair
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked
open Classical Finset PrimaryBuild

/-- At each nonprimary pair we use `n` separate output rows. Their C letters
are distinct at this pair; the other letters only have to cover each axis. -/
structure Guard {I : Type} (X : I → Type) (a b c o : I) (n : ℕ) where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ao : a ≠ o
  bo : b ≠ o
  co : c ≠ o
  pos : 0 < n
  good : X a × X b → Prop
  mark : {p // ¬ good p} → Fin n → ∀ i, X i
  pair : ∀ p r, (mark p r a,mark p r b) = p.val
  inj : ∀ p, Function.Injective (fun r => mark p r c)
  hit : ∀ i, i ≠ a → i ≠ b → i ≠ o → ∀ w : X i, ∃ p r, mark p r i = w

namespace Guard
variable {I F P J K : Type} {X : I → Type} {a b c o : I} {n : ℕ}
  (G : Guard X a b c o n)

abbrev Mark := {p // ¬ G.good p} × Fin n

abbrev Slot (X : I → Type) (a b : I) [Fintype (X a)] [Fintype (X b)] (n : ℕ) :=
  PairSlot X a b ⊕ Fin (n-1)

def first [Fintype (X a)] [Fintype (X b)] : Slot X a b n → Cut I :=
  Sum.elim (TwoList.pair X G.ab) (fun _ => single c o G.co)

variable [Fintype I] [Field F] (e : X o ≃ J × (P ⊕ G.Mark)) (R : P → (∀ i, X i) → F)

def row : P ⊕ G.Mark → (∀ i, X i) → F :=
  Sum.elim R (fun m => point (univ.erase o) F (G.mark m.1 m.2))

def data (j : J) (x : ∀ i, X i) :=
  if (e (x o)).1 = j then G.row R (e (x o)).2 x else 0

def Rich := ∀ p, G.good p → ∃ l : Fin n ↪ X c, ∀ r, ∃ x : ∀ i, X i,
  (x a,x b) = p ∧ x c = l r ∧ point (univ.erase o) F x ∈ Submodule.span F (Set.range R)

variable [Fintype K] {cuts : K → Cut I} {g : K → (∀ i, X i) → F}

theorem on_rows (early : ∀ k, o ∉ (cuts k).fixed)
    (j : J) (S : Finset (X o))
    (rows : ∀ z, e.symm (j,z) ∈ S → Gen cuts g (G.row R z)) :
    ∃ u, Free cuts u ∧ ∀ x, x o ∈ S → G.data e R j x = eval g u x := by
  have one (w : X o) : ∃ u, Free cuts u ∧ ∀ x, x o = w → w ∈ S → G.data e R j x = eval g u x := by
    obtain ⟨⟨i,z⟩,rfl⟩ := e.symm.surjective w
    by_cases h : i = j ∧ e.symm (i,z) ∈ S
    · obtain ⟨rfl,mem⟩ := h
      obtain ⟨u,du,eq⟩ := rows z mem
      exact ⟨u,du,fun x hx _ => by simp [data,hx,eq]⟩
    · exact ⟨0,fun _ _ _ _ => rfl,fun x hx mem => by
        simp [data,hx,show i ≠ j from fun eq => h ⟨eq,mem⟩,eval]⟩
  choose u du rep using one
  refine ⟨fun k x => u (x o) k x,fun k x y same => ?_,fun x hx => rep _ x rfl hx⟩
  change u (x o) k x = u (y o) k y
  rw [same o (mem_sdiff.mpr ⟨mem_univ _,early k⟩)]
  exact du _ k x y same

theorem realizes_eval {T : (∀ i, X i) → F} {u} (dg : Fixed cuts g) (du : Free cuts u)
    (eq : ∀ x, T x = eval g u x) : Rectangular.Realizes T (patterns cuts) := by
  let f (k : Fin (Fintype.card K)) (B : Finset I) :=
    let t := (Fintype.equivFin K).symm k
    if B = (cuts t).fixed then g t else u t
  refine ⟨f,?_,fun x => ?_⟩
  · intro k B hB
    let t := (Fintype.equivFin K).symm k
    change B ∈ ({(cuts t).fixed,(cuts t).rest} : Finset (Finset I)) at hB
    change Dep B (if B = (cuts t).fixed then g t else u t)
    rcases mem_insert.mp hB with rfl|h
    · rw [ite_eq_left rfl]; exact dg _
    · rw [mem_singleton.mp h,ite_eq_right (cuts t).diff.symm]; exact du _
  · rw [eq x]
    symm
    refine Fintype.sum_equiv (Fintype.equivFin K).symm _ _ fun k => ?_
    simp [patterns,Cut.pat,f,Cut.diff,Ne.symm (Cut.diff _)]

theorem realizes (early : ∀ k, o ∉ (cuts k).fixed) (dg : Fixed cuts g)
    (rows : ∀ s, Gen cuts g (R s))
    (marks : ∀ p r, Gen cuts g (point (univ.erase o) F (G.mark p r))) (j : J)
    [Fintype (X o)] : Rectangular.Realizes (G.data e R j) (patterns cuts) := by
  obtain ⟨u,du,eq⟩ := G.on_rows e R (g := g) early j univ (by
    rintro (s | ⟨p,r⟩) _
    · exact rows s
    · exact marks p r)
  exact realizes_eval dg du (fun x => eq x (mem_univ _))

/-- Once all inputs are retained, the trace condition pins every fixed factor. -/
theorem output [Fintype J] [Fintype P] [Fintype (X o)]
    (dep : ∀ r, Dep (univ.erase o) (R r)) (early : ∀ k, o ∉ (cuts k).fixed)
    (sys : ∀ r, ∃ g, Fixed cuts g ∧ (∀ s, s ≠ r → Gen cuts g (R s)) ∧
      (∀ p l, Gen cuts g (point (univ.erase o) F (G.mark p l))) ∧ ¬ Gen cuts g (R r))
    {S : ∀ i, Finset (X i)} (full : ∀ i, i ≠ o → ∀ w, w ∈ S i)
    (ext : ∀ j, Extends S (G.data e R j) (patterns cuts)) :
    Fintype.card J * Fintype.card P ≤ (S o).card := by
  let f (z : J × P) := e.symm (z.1,.inl z.2)
  have mem (z : J × P) : f z ∈ S o := by
    by_contra miss
    obtain ⟨g,dg,rows,marks,no⟩ := sys z.2
    obtain ⟨u,du,eq⟩ := G.on_rows e R (g := g) early z.1 (S o) (by
      rintro (s | ⟨p,l⟩) hs
      · exact rows s (fun h => miss (by subst s; exact hs))
      · exact marks p l)
    obtain ⟨g',v,_,dv,rep,pin,_⟩ := (ext z.1).pair dg du (fun x hx => eq x (hx o))
    let ins (x : ∀ i, X i) := Function.update x o (f z)
    apply no
    refine ⟨fun k x => v k (ins x),fun k x y h => dv k _ _ ?_,?_⟩
    · intro i hi
      by_cases io : i = o
      · subst i; simp [ins]
      · simp [ins,io,h i hi]
    · funext x
      have h : G.data e R z.1 (ins x) = R z.2 x := by
        simp only [data,ins,Function.update_self,f,Equiv.apply_symm_apply,ite_true,row,Sum.elim_inl]
        exact dep _ _ _ fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
      rw [← h,rep]
      refine sum_congr rfl fun k _ => ?_
      have diff (i) (hi : i ∈ (cuts k).fixed) : i ≠ o := fun h => early k (h ▸ hi)
      rw [pin k (ins x) (fun i hi => full i (diff i hi) _),
        dg k (ins x) x (fun i hi => Function.update_of_ne (diff i hi) _ _)]
  rw [← Fintype.card_prod,← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun z => (⟨f z,mem z⟩ : S o))
  intro z w h
  have eq := Prod.mk.inj (e.symm.injective (congrArg Subtype.val h : f z = f w))
  exact Prod.ext eq.1 (Sum.inl.inj eq.2)

#check realizes
#print axioms realizes
#check output
#print axioms output
end Guard
end SliceCore.Block.Joint.TwoList.Linked
