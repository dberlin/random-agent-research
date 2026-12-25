module

public import TwoListGuardSector

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {I F K : Type} {X : I → Type} [Field F] {a b c : I}

abbrev Except (V : Type) [Fintype V] := Fin (Fintype.card V - 1)

private def skip {V : Type} [Fintype V] (u : V) : Except V ≃ {v : V // v ≠ u} :=
  (Fintype.equivFinOfCardEq (by
    change Fintype.card {v : V // ¬ v = u} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl (fun v => v = u)]
    simp)).symm

variable [Fintype (X a)] [Fintype (X b)]

abbrev PairSlot (X : I → Type) (a b : I) [Fintype (X a)] [Fintype (X b)] :=
  Except (X a) ⊕ Except (X b)

def pair (X : I → Type) [Fintype (X a)] [Fintype (X b)] (ab : a ≠ b) : PairSlot X a b → Cut I :=
  Sum.elim (fun _ => single a b ab) (fun _ => single b a ab.symm)

variable [Fintype I]

private theorem skip_sum {V : Type} [Fintype V] (u z : V) (f : V → F) :
    (∑ k : Except V, (if z = (skip u k).val then (1:F) else 0) * f (skip u k).val) =
      if z = u then 0 else f z := by
  rw [Equiv.sum_comp (skip u) (fun v => (if z = v.val then (1:F) else 0) * f v.val)]
  by_cases h : z = u
  · subst z
    exact (sum_eq_zero fun v _ => by simp [Ne.symm v.property]).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h,sum_eq_single (⟨z,h⟩ : {v : V // v ≠ u})]
    · simp
    · intro v _ hv
      simp [show z ≠ v.val from fun e => hv (Subtype.ext e.symm)]
    · simp

/-- Coordinate slices avoiding the specified pair, with the right-hand slices
used only in the one remaining row. -/
theorem avoid (ab : a ≠ b) (T : (∀ i, X i) → F) (s : X a) (t : X b) :
    ∃ g u, Fixed (pair X ab) g ∧ Free (pair X ab) u ∧
      (∀ x, (x a = s → x b = t → T x = 0) → T x = eval g u x) ∧
      ∀ x, x a = s → x b = t → ∀ k, g k x = 0 := by
  let g : PairSlot X a b → (∀ i, X i) → F := Sum.elim
    (fun k x => if x a = (skip s k).val then 1 else 0)
    (fun k x => if x b = (skip t k).val then 1 else 0)
  let u : PairSlot X a b → (∀ i, X i) → F := Sum.elim
    (fun k x => T (Function.update x a (skip s k).val))
    (fun k x => if x a = s then T (Function.update x b (skip t k).val) else 0)
  refine ⟨g,u,?_,?_,?_,?_⟩
  · rintro (k|k)
    · exact slice_fixed ab (fun z => if z = (skip s k).val then 1 else 0)
    · exact slice_fixed ab.symm (fun z => if z = (skip t k).val then 1 else 0)
  · rintro (k|k)
    · exact slice_free ab T _
    · intro x y same
      have e : T (Function.update x b (skip t k).val) = T (Function.update y b (skip t k).val) :=
        slice_free ab.symm T _ x y same
      simp only [u,Sum.elim_inr,e,same a (by simp [pair,Cut.rest,single,ab])]
  · intro x h
    simp only [eval,Fintype.sum_sum_type,g,u,Sum.elim_inl,Sum.elim_inr]
    rw [skip_sum s (x a) (fun v => T (Function.update x a v)),
      skip_sum t (x b) (fun v => if x a = s then T (Function.update x b v) else 0)]
    by_cases ha : x a = s
    · by_cases hb : x b = t
      · simp [ha,hb,h ha hb]
      · simp [ha,hb]
    · simp [ha]
  · rintro x ha hb (k|k)
    · simp [g,ha,Ne.symm (skip s k).property]
    · simp [g,hb,Ne.symm (skip t k).property]

/-- A pair reserved exclusively for a letter of the third axis forces that letter. -/
theorem force_key [Fintype K] {L : K → Cut I} {S : ∀ i, Finset (X i)}
    {T : (∀ i, X i) → F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : PairSlot X a b → K) (inj : Function.Injective e) (part : ∀ k, L (e k) = pair X ab k)
    (ext : Extends S T (patterns L)) (base : ∀ i, (S i).Nonempty)
    (ha : ∀ s, s ∈ S a) (hb : ∀ t, t ∈ S b)
    (s : X a) (t : X b) (w : X c)
    (key : ∀ x, x a = s → x b = t → T x = if x c = w then 1 else 0) : w ∈ S c := by
  by_contra miss
  obtain ⟨g,u,dg,du,fit,zero⟩ := avoid ab T s t
  have eq (x) (hx : ∀ i, x i ∈ S i) : T x = eval g u x := by
    apply fit
    exact fun hs ht => (key x hs ht).trans (ite_eq_right fun h : x c = w => miss (h ▸ hx c))
  have pin : ∀ k i, i ∈ (pair X ab k).fixed → ∀ z, z ∈ S i := by
    rintro (k|k) i hi
    · obtain rfl := mem_singleton.mp (show i ∈ ({a} : Finset I) from hi); exact ha
    · obtain rfl := mem_singleton.mp (show i ∈ ({b} : Finset I) from hi); exact hb
  obtain ⟨v,_,full⟩ := ext.sublist e inj part dg du eq pin c
  choose y hy using base
  let x := Function.update (Function.update (Function.update y a s) b t) c w
  have hs : x a = s := by simp [x,ac,ab]
  have ht : x b = t := by simp [x,bc]
  have hx (i) (hi : i ≠ c) : x i ∈ S i := by
    by_cases ia : i = a
    · subst i; exact ha _
    by_cases ib : i = b
    · subst i; exact hb _
    simpa [x,ia,ib,hi] using hy i
  have h := full x hx
  rw [key x hs ht,ite_eq_left (by simp [x])] at h
  exact one_ne_zero (h.trans (sum_eq_zero fun k _ => by rw [zero x hs ht k,zero_mul]))

private theorem kill {V : Type} [Fintype V] [Nonempty V] (f : Except V → V → F) :
    ∃ w : V → F, (∃ z, w z = 1) ∧ ∀ k, ∑ z, w z * f k z = 0 := by
  let L : (V → F) →ₗ[F] (Except V → F) :=
    { toFun := fun w k => ∑ z, w z * f k z
      map_add' := by intros; funext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum,mul_assoc] }
  obtain ⟨w,D,hw,_,size,one⟩ := exists_killing_vector L univ
  simp only [card_univ,Except,Fintype.card_fin] at size
  have pos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ⟨w,⟨z,one z hz⟩,fun k => congrFun hw k⟩

def xy (_ab : a ≠ b) (x : ∀ i, X i) (s : X a) (t : X b) :=
  Function.update (Function.update x a s) b t

/-- The first-list obstruction is a product of nonzero forms, common to
all matrix slices. This uses no extension of the coefficient field. -/
theorem product_kill [∀ i, Nonempty (X i)] (ab : a ≠ b) {T : (∀ i, X i) → F}
    {g u : PairSlot X a b → (∀ i, X i) → F} (dg : Fixed (pair X ab) g)
    (du : Free (pair X ab) u) (rep : ∀ x, T x = eval g u x) :
    ∃ (p : X a → F) (q : X b → F), (∃ s, p s = 1) ∧ (∃ t, q t = 1) ∧
      ∀ x, ∑ s, ∑ t, p s * q t * T (xy ab x s t) = 0 := by
  let x₀ : ∀ i, X i := Classical.arbitrary _
  let A (k) (s) := g (.inl k) (Function.update x₀ a s)
  let B (k) (t) := g (.inr k) (Function.update x₀ b t)
  obtain ⟨p,hp,pa⟩ := kill A
  obtain ⟨q,hq,qb⟩ := kill B
  refine ⟨p,q,hp,hq,fun x => ?_⟩
  have fac (s t) : T (xy ab x s t) = eval g u (xy ab x s t) := rep _
  have left (k s t) : g (.inl k) (xy ab x s t) * u (.inl k) (xy ab x s t) =
      A k s * u (.inl k) (Function.update x b t) := by
    apply congrArg₂ (· * ·)
    · apply dg; simp [pair,single,xy,ab]
    · apply du
      intro i hi
      have ia : i ≠ a := by simpa [pair,single,Cut.rest] using hi
      by_cases ib : i = b
      · subst i; simp [xy]
      · simp [xy,ia,ib]
  have right (k s t) : g (.inr k) (xy ab x s t) * u (.inr k) (xy ab x s t) =
      B k t * u (.inr k) (Function.update x a s) := by
    apply congrArg₂ (· * ·)
    · apply dg; simp [pair,single,xy]
    · apply du
      intro i hi
      have ib : i ≠ b := by simpa [pair,single,Cut.rest] using hi
      simp [xy,ib]
  simp only [fac,eval,Fintype.sum_sum_type,left,right,mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm]
  have L (t : X b) : ∑ s, ∑ k, p s * q t * (A k s * u (.inl k) (Function.update x b t)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    simp_rw [mul_mul_mul_comm (p _) (q _) (A k _) _,← sum_mul,pa,zero_mul]
  have R (s : X a) : ∑ t, ∑ k, p s * q t * (B k t * u (.inr k) (Function.update x a s)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    simp_rw [mul_comm (p s) (q _),mul_mul_mul_comm (q _) (p _) (B k _) _,← sum_mul,qb,zero_mul]
  simp [L,R]

#check force_key
#print axioms force_key
#check product_kill
#print axioms product_kill
end SliceCore.Block.Joint.TwoList
