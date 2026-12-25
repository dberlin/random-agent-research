module

public import PrimaryDiagonal
public import PrimaryRecursion
public import AuxiliaryPencil

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {n k m : ℕ}

/-- Number the product of point labels only after choosing the diagonal. -/
private theorem pack_diagonal {T : Type} [Fintype T] {X : Axis n → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {A : Finset (Axis n)}
    {l : ℕ} {c : Fin l → Cut (Axis n)} {p : T → ∀ i, X i}
    (axes : initial n m = A) (size : points k m = Fintype.card T)
    (width : ∀ i, Fintype.card (X i) ≤ 4^m * k^increment i.val) (cost : l ≤ 4^m*k^2)
    (early : ∀ j, (c j).fixed ⊆ A) (sys : ∀ F : Type, ∀ [Field F], Primary A F c p)
    (diag : Fin (k^2) → T) (extra : T)
    (inject : ∀ i : Axis n, i.val < m → Function.Injective (fun v => p (diag v) i))
    (spans : ∀ i : Axis n, i.val = 1 → ∀ z, ∃ v, p z i = p (diag v) i)
    (outside : ∀ i : Axis n, i.val = 2 → 2 < m → ∀ v, p extra i ≠ p (diag v) i)
    (spare : ∀ i : Axis n, i.val < m → ∃ y, ∀ v, y ≠ p (diag v) i) :
    ∃ P : Prefix (I := Axis n) Fin.val k (4^m) m, Nonempty (Diagonal P) := by
  obtain ⟨e⟩ : Nonempty (Fin (points k m) ≃ T) :=
    Fintype.card_eq.mp ((Fintype.card_fin _).trans size)
  have support (j) (i) (hi : i ∈ (c j).fixed) : i.val < m :=
    (mem_filter.mp (axes.symm ▸ early j hi : i ∈ initial n m)).2
  have primary (F : Type) [Field F] : Primary (initial n m) F c (p ∘ e) := by
    rw [axes]
    intro r
    obtain ⟨g,f,d,h,z,ne⟩ := sys F (e r)
    exact ⟨g,f,d,fun s diff => h (e s) (e.injective.ne diff),z,ne⟩
  let P : Prefix (I := Axis n) Fin.val k (4^m) m :=
    ⟨X,inferInstance,inferInstance,width,l,cost,c,support,p ∘ e,primary⟩
  refine ⟨P,⟨⟨e.symm ∘ diag,?_,?_,e.symm extra,?_,?_⟩⟩⟩
  · simpa only [P,Function.comp_apply,Equiv.apply_symm_apply] using inject
  · intro i hi z
    simpa only [P,Function.comp_apply,Equiv.apply_symm_apply] using spans i hi (e z)
  · simpa only [P,Function.comp_apply,Equiv.apply_symm_apply] using outside
  · simpa only [P,Function.comp_apply,Equiv.apply_symm_apply] using spare

private theorem two_le_increment (i : ℕ) : 2 ≤ increment i := by
  rcases i with _ | _ | i <;> simp [increment]

/-- Use the ordinary square diagonal, leaving one unused letter on each axis. -/
private theorem rich_base (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ P : Prefix (I := Axis n) Fin.val k (4^2) 2, Nonempty (Diagonal P) := by
  let a : Axis n := ⟨0,by omega⟩
  let b : Axis n := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  let X (_ : Axis n) := Fin (k^2+1)
  let p (s : Fin (k^2) × Fin (k^2)) (i : Axis n) : X i :=
    (if i.val = 1 then s.2 else s.1).castSucc
  let : DecidableEq (Axis n) := fun _ _ => Classical.propDecidable _
  have axes : initial n 2 = {a,b} := by
    ext i
    simp only [initial,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,a,b,Fin.ext_iff]
    omega
  have sys (F : Type) [Field F] : Primary {a,b} F (Primary.baseCuts ab (k^2)) p :=
    Primary.base (X := X) ab Fin.castSuccEmb Fin.castSuccEmb (by intro; rfl) (by intro; rfl)
  let z : Fin (k^2) := ⟨0,by positivity⟩
  refine pack_diagonal axes ?_ ?_ ?_ (Primary.baseCuts_early ab _) sys
    (fun v => (v,v)) (z,z) ?_ ?_ ?_ ?_
  · simp [points,prod_range_succ,increment]
  · intro i
    rw [Fintype.card_fin]
    have := Nat.pow_le_pow_right (show 0 < k by omega) (two_le_increment i.val)
    have : 0 < k^2 := by positivity
    norm_num; omega
  · norm_num; omega
  · intro i _
    simpa only [p,ite_self] using Fin.castSucc_injective (k^2)
  · intro i hi s
    exact ⟨s.2,by simp [p,hi]⟩
  · intro _ _ h; omega
  · intro i _
    exact ⟨Fin.last _,fun v => (Fin.castSucc_ne_last _).symm⟩

/-- Each step adds a fresh alphabet beside the primary and auxiliary sectors.
The last new letter extends the extra point, never a diagonal point. -/
private theorem rich_next (hm : 2 ≤ m) (hn : m < n) (hk : 2 ≤ k)
    (P : Prefix (I := Axis n) Fin.val k (4^m) m) (D : Diagonal P) :
    ∃ Q : Prefix (I := Axis n) Fin.val k (4^(m+1)) (m+1), Nonempty (Diagonal Q) := by
  obtain ⟨w,J,l,c,pos,width,cost,sub,early,aux⟩ := AuxPencil.auxiliary hm hn.le hk
  let d : Axis n := ⟨m,by omega⟩
  let r (i : Axis n) := k^(increment i.val - 2)
  let X (i : Axis n) := (P.Y i ⊕ Fin (w i)) ⊕ Fin (k^2*r i+1)
  let : ∀ i, Fintype (P.Y i) := P.finite
  let : ∀ i, Nonempty (P.Y i) := P.populated
  let : ∀ i, Nonempty (Fin (w i)) := fun i => ⟨⟨0,pos i⟩⟩
  let : DecidableEq (Axis n) := fun _ _ => Classical.propDecidable _
  have nxt : initial n (m+1) = insert d (initial n m) := by
    ext i
    simp only [initial,mem_insert,mem_filter,mem_univ,true_and,d,Fin.ext_iff]
    omega
  have ne : (initial n m).Nonempty := ⟨⟨0,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp; omega⟩⟩
  have hd : d ∉ initial n m := by simp [d,initial]
  have out : ∃ i, i ∉ insert d (initial n m) := by
    rw [← nxt]; exact ⟨Fin.last n,by simp [initial]; omega⟩
  obtain ⟨cuts,q,support,prev,last,sys⟩ := Primary.step_uniform (X := X) (t := k^2) P.primary aux
    (fun j i hi => mem_filter.mpr ⟨mem_univ _,P.early j i hi⟩) early ne hd sub out
    (by positivity) (fun _ _ => .inl) .inr
  let e := Fin.castLEEmb (show k^2 ≤ k^2*r d from Nat.le_mul_of_pos_right _ (by unfold r; positivity))
  let diag (v : Fin (k^2)) := (D.diag v,(e v).castSucc)
  let extra := (D.extra,Fin.last (k^2*r d))
  have old (s) (i : Axis n) (hi : i.val < m) : q s i = Sum.inl (.inl (P.p s.1 i)) :=
    prev s i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have miss (v) : q extra d ≠ q (diag v) d := by
    rw [last,last]
    exact fun eq => (Fin.castSucc_ne_last (e v)).symm (Sum.inr.inj eq)
  refine pack_diagonal nxt ?_ ?_ ?_ support sys diag extra ?_ ?_ ?_ ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,next_points hm]
  · intro i
    have h := P.width i
    have hw := width i
    have big : k^increment i.val ≤ 4^m*k^increment i.val := Nat.le_mul_of_pos_left _ (by positivity)
    have kp : 0 < k^increment i.val := by positivity
    simp only [X,r,Fintype.card_sum,Fintype.card_fin,← pow_add,
      Nat.add_sub_of_le (two_le_increment i.val),pow_succ 4 m,mul_right_comm (4^m) 4]
    omega
  · have prevCost := P.cost
    have big : k^2 ≤ 4^m*k^2 := Nat.le_mul_of_pos_left _ (by positivity)
    have kp : 0 < k^2 := by positivity
    rw [pow_succ 4 m,mul_right_comm (4^m) 4]
    omega
  · intro i hi v u h
    change q (diag v) i = q (diag u) i at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · rw [old _ _ hlt,old _ _ hlt] at h
      exact D.inject i hlt (Sum.inl.inj (Sum.inl.inj h))
    · have : i = d := Fin.ext heq
      subst i
      rw [last,last] at h
      exact e.injective (Fin.castSucc_injective _ (Sum.inr.inj h))
  · intro i hi s
    obtain ⟨v,hv⟩ := D.spans i hi s.1
    have lt : i.val < m := by omega
    exact ⟨v,by rw [old _ _ lt,old _ _ lt,hv]⟩
  · intro i hi h v
    rcases Nat.lt_or_eq_of_le (show i.val ≤ m by omega) with hlt | heq
    · rw [old _ _ hlt,old _ _ hlt]
      exact fun eq => D.outside i hi (by omega) v (Sum.inl.inj (Sum.inl.inj eq))
    · have : i = d := Fin.ext heq
      subst i
      exact miss v
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · refine ⟨Sum.inr (Fin.last _),fun v => ?_⟩
      rw [old _ _ hlt]; exact Sum.inr_ne_inl
    · have : i = d := Fin.ext heq
      subst i
      exact ⟨q extra d,miss⟩

/-- The primary induction with a common diagonal and a further label for the small box. -/
theorem rich_prefixes {n k : ℕ} (hk : 2 ≤ k) (m : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    ∃ P : Prefix (I := Axis n) Fin.val k (4^n) m, Nonempty (Diagonal P) := by
  have exactSize : ∃ P : Prefix (I := Axis n) Fin.val k (4^m) m, Nonempty (Diagonal P) := by
    induction m, hm using Nat.le_induction with
    | base => exact rich_base hn hk
    | succ m hm ih =>
      obtain ⟨P,⟨D⟩⟩ := ih (by omega)
      exact rich_next hm hn hk P D
  obtain ⟨P,⟨D⟩⟩ := exactSize
  have le : 4^m ≤ 4^n := Nat.pow_le_pow_right (by decide) hn
  exact ⟨⟨P.Y,P.finite,P.populated,fun i => (P.width i).trans (Nat.mul_le_mul_right _ le),
    P.n,P.cost.trans (Nat.mul_le_mul_right _ le),P.cuts,P.early,P.p,P.primary⟩,
    ⟨⟨D.diag,D.inject,D.spans,D.extra,D.outside,D.spare⟩⟩⟩

#check rich_prefixes
#print axioms rich_prefixes
end SliceCore.Block.Joint.TwoList
