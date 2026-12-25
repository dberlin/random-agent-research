module
public import LinkedNextTriple
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Guard
open Classical Finset PrimaryBuild
variable {I F J P : Type} {X : I → Type} {a b c o : I} {n : ℕ}
  (G : Guard X a b c o n) [Fintype I] [Field F] [Fintype (X a)] [Fintype (X b)]
  [∀ i, Nonempty (X i)]

omit [∀ i, Nonempty (X i)] in
private theorem fit (T : (∀ i, X i) → F) (S : ∀ i, Finset (X i))
    (s : X a) (t : X b) (l : Fin (n-1) ↪ X c)
    (small : ∀ x, (∀ i, x i ∈ S i) → x a = s → x b = t → T x ≠ 0 → x c ∈ Set.range l) :
    ∃ g u, Fixed G.first g ∧ Free G.first u ∧ ∀ x, (∀ i, x i ∈ S i) → T x = eval g u x := by
  let A (r : Fin (n-1)) (x : ∀ i, X i) : F := if x c = l r then 1 else 0
  let U (r : Fin (n-1)) (x : ∀ i, X i) := T (Function.update x c (l r))
  let V := T - eval A U
  obtain ⟨g,u,dg,du,eq,_⟩ := avoid G.ab V s t
  refine ⟨Sum.elim g A,Sum.elim u U,?_,?_,fun x hx => ?_⟩
  · rintro (k | r)
    · exact dg k
    · exact slice_fixed G.co (fun w => if w = l r then 1 else 0)
  · rintro (k | r)
    · exact du k
    · exact slice_free G.co T _
  · have h : V x = eval g u x := by
      apply eq
      intro ha hb
      change T x - (∑ r, A r x * U r x) = 0
      by_cases hit : x c ∈ Set.range l
      · obtain ⟨r,hr⟩ := hit
        rw [sum_eq_single r]
        · simp [A,U,hr]
        · intro v _ hv
          simp [A,show x c ≠ l v from fun e => hv (l.injective (e.symm.trans hr.symm))]
        · simp
      · have zero : T x = 0 := by_contra fun ne => hit (small x hx ha hb ne)
        simp [zero,A,show ∀ r, x c ≠ l r from fun r e => hit ⟨r,e.symm⟩]
    rw [eval_split]
    exact sub_eq_iff_eq_add.mp h

variable (e : X o ≃ J × (P ⊕ G.Mark)) (R : P → (∀ i, X i) → F)

omit [∀ i, Nonempty (X i)] [Fintype (X a)] [Fintype (X b)] in
private theorem identify (supp : ∀ r x, ¬ G.good (x a,x b) → R r x = 0)
    (j : J) (p : {p // ¬ G.good p}) (x : ∀ i, X i) (hxy : (x a,x b) = p.val)
    (nz : G.data e R j x ≠ 0) : ∃ r, ∀ i, i ≠ o → x i = G.mark p r i := by
  unfold data at nz
  split at nz
  · cases h : (e (x o)).2 with
    | inl s =>
      rw [h] at nz
      exact (nz (supp s x (hxy.symm ▸ p.property))).elim
    | inr m =>
      obtain ⟨q,r⟩ := m
      rw [h] at nz
      have same : ∀ i ∈ univ.erase o, x i = G.mark q r i := by
        by_contra ne
        exact nz (ite_eq_right ne)
      have pq : p = q := Subtype.ext (hxy.symm.trans ((Prod.ext (same a (by simp [G.ao]))
        (same b (by simp [G.bo]))).trans (G.pair q r)))
      subst q
      exact ⟨r,fun i hi => same i (by simp [hi])⟩
  · exact (nz rfl).elim

omit [∀ i, Nonempty (X i)] [Fintype I] [Fintype (X a)] [Fintype (X b)] in
private theorem skip (p : {p // ¬ G.good p}) (r : Fin n) :
    ∃ l : Fin (n-1) ↪ X c, ∀ v, v ≠ r → G.mark p v c ∈ Set.range l := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ n =>
    refine ⟨⟨fun v => G.mark p (r.succAbove v) c,fun _ _ h =>
      Fin.succAbove_right_injective (G.inj p h)⟩,fun v hv => ?_⟩
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hv
    exact ⟨i,rfl⟩

/-- Deleting even one letter admits the guard list: avoid its marked pair
and cover only the surviving `n-1` letters there. -/
theorem inputs (dep : ∀ r, Dep (univ.erase o) (R r)) (rich : G.Rich R)
    (supp : ∀ r x, ¬ G.good (x a,x b) → R r x = 0) (j : J) {S : ∀ i, Finset (X i)}
    (ext : Extends S (G.data e R j) (patterns G.first)) : ∀ i, i ≠ o → ∀ w, w ∈ S i := by
  intro i io w
  by_contra miss
  apply G.guard_impossible e R dep rich j
  suffices ∃ g u, Fixed G.first g ∧ Free G.first u ∧
      ∀ x, (∀ i, x i ∈ S i) → G.data e R j x = eval g u x by
    obtain ⟨g,u,dg,du,fit⟩ := this
    obtain ⟨g',u',dg',du',eq,_⟩ := ext.pair dg du fit
    exact realizes_eval dg' du' eq
  obtain ⟨p,r,_⟩ := G.hit c G.ac.symm G.bc.symm G.co (Classical.arbitrary _)
  obtain ⟨l,_⟩ := G.skip p r
  by_cases ia : i = a
  · subst i
    exact G.fit _ _ w (Classical.arbitrary _) l (fun x hx ha _ _ => (miss (ha ▸ hx a)).elim)
  by_cases ib : i = b
  · subst i
    exact G.fit _ _ (Classical.arbitrary _) w l (fun x hx _ hb _ => (miss (hb ▸ hx b)).elim)
  obtain ⟨q,v,hv⟩ := G.hit i ia ib io w
  obtain ⟨m,all⟩ := G.skip q v
  refine G.fit _ _ q.val.1 q.val.2 m ?_
  intro x hx ha hb nz
  obtain ⟨z,hz⟩ := G.identify e R supp j q x (Prod.ext ha hb) nz
  rw [hz c G.co]
  exact all z (fun h => miss (by subst z; rw [← hv,← hz i io]; exact hx i))

#check inputs
#print axioms inputs
end SliceCore.Block.Joint.TwoList.Linked.Guard
