module
public import LinkedNextData
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Guard
open Classical Finset PrimaryBuild
variable {I F P J : Type} {X : I → Type} {a b c o : I} {n : ℕ}
  (G : Guard X a b c o n) [Fintype I] [Field F] [Fintype (X a)] [Fintype (X b)]
  [∀ i, Nonempty (X i)]
private abbrev Tuple (X : I → Type) := ∀ i, X i
local notation "Pt" => Tuple X

private def at3 (l : Fin n ↪ X c) (x : Pt) (r : Fin n) (s : X a) (t : X b) :=
  xy G.ab (Function.update x c (l r)) s t

private def test (p : X a → F) (q : X b → F) (l : Fin n ↪ X c) (w : Fin n → F)
    (x : Pt) : (Pt → F) →ₗ[F] F :=
  ∑ r, ∑ s, ∑ t, (w r * (p s * q t)) • (LinearMap.proj (G.at3 l x r s t) : (Pt → F) →ₗ[F] F)

omit [∀ i, Nonempty (X i)] [Fintype I] in
private theorem test_apply (p : X a → F) (q : X b → F) (l : Fin n ↪ X c) (w : Fin n → F)
    (x : Pt) (T : Pt → F) :
    G.test p q l w x T = ∑ r, w r * ∑ s, ∑ t, p s * q t * T (G.at3 l x r s t) := by
  simp only [test,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    mul_assoc,mul_sum]

/-- Contract the first two axes, then annihilate the remaining singleton
factors on any prescribed `n` letters. The weights work on every fibre. -/
private theorem triple {T : Pt → F} {g u : Slot X a b n → Pt → F}
    (dg : Fixed G.first g) (du : Free G.first u) (rep : ∀ x, T x = eval g u x) :
    ∃ (p : X a → F) (q : X b → F), (∃ s, p s = 1) ∧ (∃ t, q t = 1) ∧
      ∀ l : Fin n ↪ X c, ∃ w : Fin n → F, (∃ i, w i = 1) ∧ ∀ x, G.test p q l w x T = 0 := by
  let v := fun k => g (.inr k)
  let z := fun k => u (.inr k)
  have fit (x) : (T - eval v z) x = eval (fun k => g (.inl k)) (fun k => u (.inl k)) x := by
    simp only [Pi.sub_apply,rep,eval,Fintype.sum_sum_type,v,z,add_sub_cancel_right]
  obtain ⟨p,q,hp,hq,kill⟩ := product_kill G.ab (g := fun k => g (.inl k)) (u := fun k => u (.inl k))
    (fun k => dg (.inl k)) (fun k => du (.inl k)) fit
  refine ⟨p,q,hp,hq,fun l => ?_⟩
  let b₀ : Pt := Classical.arbitrary _
  let A (k) (r) := v k (Function.update b₀ c (l r))
  let L : (Fin n → F) →ₗ[F] (Fin (n-1) → F) :=
    { toFun := fun w k => ∑ r, w r * A k r
      map_add' := by intros; funext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum,mul_assoc] }
  obtain ⟨w,D,zero,_,size,one⟩ := exists_killing_vector L univ
  simp only [card_univ,Fintype.card_fin] at size
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < D.card by have := G.pos; omega)
  refine ⟨w,⟨r,one r hr⟩,fun x => ?_⟩
  have sub : G.test p q l w x (T - eval v z) = 0 := by
    rw [test_apply]
    exact sum_eq_zero fun r _ => mul_eq_zero_of_right _ (kill (Function.update x c (l r)))
  rw [map_sub,sub_eq_zero] at sub
  rw [sub,test_apply]
  have fac (r s t k) : v k (G.at3 l x r s t) * z k (G.at3 l x r s t) =
      A k r * z k (xy G.ab x s t) := by
    apply congrArg₂ (· * ·)
    · apply dg (.inr k)
      simp [first,single,at3,xy,G.ac.symm,G.bc.symm]
    · apply du (.inr k)
      intro i hi
      have ic : i ≠ c := by simpa [first,Cut.rest,single] using hi
      by_cases ia : i = a
      · subst i; simp [at3,xy,G.ab]
      by_cases ib : i = b
      · subst i; simp [at3,xy]
      simp [at3,xy,ia,ib,ic]
  simp only [eval,fac,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have van : ∑ r, w r * A k r = 0 := congrFun zero k
  simp_rw [mul_left_comm (w _) (p s * q t),← mul_assoc (w _) (A k _),← mul_sum,← sum_mul,van,
    zero_mul,mul_zero]

omit [∀ i, Nonempty (X i)] in
private theorem detect (p : X a → F) (q : X b → F) (l : Fin n ↪ X c) (w : Fin n → F)
    (x : Pt) (r : Fin n) (hc : x c = l r) :
    G.test p q l w x (point (univ.erase o) F x) = w r * (p (x a) * q (x b)) := by
  rw [test_apply,sum_eq_single r]
  · rw [sum_eq_single (x a),sum_eq_single (x b)]
    · simp [at3,xy,← hc,point]
    · intro t _ ht
      have ne : ¬ ∀ i ∈ univ.erase o, G.at3 l x r (x a) t i = x i := fun h =>
        ht (by simpa [at3,xy] using h b (by simp [G.bo]))
      simp only [point,ite_eq_right ne,mul_zero]
    · simp
    · intro s _ hs
      exact sum_eq_zero fun t _ => by
        have ne : ¬ ∀ i ∈ univ.erase o, G.at3 l x r s t i = x i := fun h =>
          hs (by simpa [at3,xy,G.ab] using h a (by simp [G.ao]))
        simp only [point,ite_eq_right ne,mul_zero]
    · simp
  · intro i _ hi
    apply mul_eq_zero_of_right
    exact sum_eq_zero fun s _ => sum_eq_zero fun t _ => by
      have ne : ¬ ∀ k ∈ univ.erase o, G.at3 l x i s t k = x k := fun h => hi (l.injective
        (by simpa [at3,xy,G.ac.symm,G.bc.symm,hc] using h c (by simp [G.co])))
      simp only [point,ite_eq_right ne,mul_zero]
  · simp

variable (e : X o ≃ J × (P ⊕ G.Mark)) (R : P → (∀ i, X i) → F)

theorem guard_impossible (dep : ∀ r, Dep (univ.erase o) (R r)) (rich : G.Rich R) (j : J) :
    ¬ Rectangular.Realizes (G.data e R j) (patterns G.first) := by
  rintro ⟨f,df,eq⟩
  obtain ⟨dg,du,rep⟩ := decode (c := G.first) df
  obtain ⟨p,q,⟨s,hs⟩,⟨t,ht⟩,kill⟩ := G.triple (T := G.data e R j) dg du (fun x => (eq x).trans (rep x))
  have ample : ∃ l : Fin n ↪ X c, ∀ r, ∃ x : Pt, (x a,x b) = (s,t) ∧ x c = l r ∧
      point (univ.erase o) F x ∈ Submodule.span F (Set.range (G.row R)) := by
    by_cases h : G.good (s,t)
    · obtain ⟨l,hl⟩ := rich (s,t) h
      refine ⟨l,fun r => ?_⟩
      obtain ⟨x,hx,hc,mem⟩ := hl r
      exact ⟨x,hx,hc,Submodule.span_mono (by rintro _ ⟨k,rfl⟩; exact ⟨.inl k,rfl⟩) mem⟩
    · let v := (⟨(s,t),h⟩ : {v // ¬ G.good v})
      exact ⟨⟨_,G.inj v⟩,fun r => ⟨G.mark v r,G.pair _ _,rfl,Submodule.subset_span ⟨.inr (v,r),rfl⟩⟩⟩
  obtain ⟨l,hl⟩ := ample
  obtain ⟨w,⟨r,hr⟩,van⟩ := kill l
  obtain ⟨x,hx,hc,mem⟩ := hl r
  have annih : Submodule.span F (Set.range (G.row R)) ≤ LinearMap.ker (G.test p q l w x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    let y := Function.update x o (e.symm (j,z))
    have dr : Dep (univ.erase o) (G.row R z) := by
      cases z with
      | inl k => exact dep k
      | inr m => exact dep_point _ _
    have hz (i u v) : G.data e R j (G.at3 l y i u v) = G.row R z (G.at3 l x i u v) := by
      have out : G.at3 l y i u v o = e.symm (j,z) := by
        simp [at3,xy,y,G.ao.symm,G.bo.symm,G.co.symm]
      simp only [data,out,Equiv.apply_symm_apply,ite_true]
      apply dr
      intro m hm
      by_cases ma : m = a
      · subst m; simp [at3,xy,G.ab]
      by_cases mb : m = b
      · subst m; simp [at3,xy]
      by_cases mc : m = c
      · subst m; simp [at3,xy,ma,mb]
      simp [at3,xy,y,ma,mb,mc,(mem_erase.mp hm).1]
    have h := van y
    rw [test_apply] at h
    change G.test p q l w x (G.row R z) = 0
    rw [test_apply]
    simpa only [hz] using h
  have h := LinearMap.mem_ker.mp (annih mem)
  rw [G.detect p q l w x r hc,hr,(Prod.mk.inj hx).1,(Prod.mk.inj hx).2,hs,ht,one_mul,one_mul] at h
  exact one_ne_zero h

#check guard_impossible
#print axioms guard_impossible
end SliceCore.Block.Joint.TwoList.Linked.Guard
