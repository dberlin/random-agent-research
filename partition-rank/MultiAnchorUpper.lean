module

public import MultiAnchorPaid

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix

variable {I W F : Type*} {n : I → ℕ} [Field F] [Fintype W] [DecidableEq W] [DecidableEq I]
    {s : Finset I} {i : I} {T : Tensor n W F} {P : Matrix W W F}

set_option maxHeartbeats 1000000 in
theorem solve (split : Splits T) (ready : Ready T s P) :
    Paid s (fun p => P * T (place s p)) (tariff s P.rank) := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨B,S,e,_⟩ := ready (fun _ _ => false)
    rw [e,mask_rank]
    apply Paid.of_index (fun l : S => ⟨fun _ _ => 1,fun _ _ => 1,fun u => B.C u l.val,B.D l.val⟩)
    · simp [tariff,envelope,leading]
    intro p _ u v
    rw [show place ∅ p = base n by simp [place,base],split.1,mul_one,mask_entry]
    simpa [Term.eval] using (sum_attach S (fun l => B.C u l * B.D l v)).symm
  | insert i s hi ih =>
    choose B S f e diag ready' using ready.split hi
    have size (z) : (S z).card = P.rank := by rw [e z,mask_rank]
    have recPrice (z) (q : Pat (S z) (f z)) := ih (ready' z q)
    simp only [mask_rank] at recPrice
    obtain ⟨z,g,hg,bound⟩ := choose_orientation s i hi P.rank S f size
    let J := Fin (n i)
    have full (a : J → Bool) (x y : Option J → (J → F) → F) :
        Paid (insert i s) (layer T s P i (fun u v => (B a).op (fun l => x u (f a l) * y v (f a l))))
          (tariff s P.rank) := by
      have h := spectral_price hi P (B a) (S a) (e a) (f a) (recPrice a) x y (fun _ => False)
        (by simp)
      simp only [ite_false] at h
      exact h.mono ((parts_price s (S a) (f a)).trans_eq (congrArg (tariff s) (size a)))
    have val (u : Option J) (b : W → J → F) (l : W) : value id u (b l) = value b u l := by cases u <;> rfl
    have err (j : J) : Paid (insert i s) (layer T s P i
        (correction z (B (flip j z)) (f (flip j z)) j (g j)))
        (loss s (S (flip j z)) (f (flip j z)) j (g j)) := by
      let a := flip j z
      let x := single j (delta id j (g j))
      let skip := fun q : J → F => q j = g j q
      have zero (q) (h : skip q) (u) : x u q = 0 := by
        simp [x,single,delta,show q j = g j q from h]
      have pay := spectral_price hi P (B a) (S a) (e a) (f a) (recPrice a)
      cases h : z j
      · have p := pay x (keep z false id) skip (by intro q hq u v; rw [zero _ hq,zero_mul])
        apply p.congr
        intros; simp only [layer,correction,h,Bool.false_eq_true,↓reduceIte,keep,val,x,single,delta,id_eq,a]
      · have p := pay (keep z true id) x skip (by intro q hq u v; rw [zero _ hq,mul_zero])
        apply p.congr
        intros; simp only [layer,correction,h,↓reduceIte,keep,val,x,single,delta,id_eq,a]
    have first := full z (keep z true id) (fun y q => keep z false id y q + predict z false id g y q)
    have second := full z (predict z true id g) (keep z false id)
    have third := full (other z) (rest z true id) (rest z false id)
    have cost := (((first.add second).add third).add (Paid.sum err))
    rw [show (3:ℝ) = 1+1+1 by norm_num,add_mul,add_mul,one_mul] at bound
    have same : @insert I (Finset I) (@instInsert I (fun a b => propDecidable (a = b))) i s =
        insert i s := by ext; simp
    rw [same] at bound
    apply (cost.mono bound).congr
    intro p hp
    rw [split.2 s i hi p hp,← exact_completion _ B f diag z g hg _ _ (hp i)]
    have pred (b : Bool) (u : Option J) (l : W) :
        predict z b id g u (f z l) = predict z b (f z) g u l := by cases u <;> rfl
    simp only [layer,Pi.add_apply,mains,extras_at,Finset.sum_apply,keep,rest,pred,val,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    rfl

variable [Fintype I]

/-- All alphabet sizes and every invertible anchor; the disjoint side uses
ordinary words on arbitrary boxes, not a supplied system of eigenvectors. -/
theorem upper (h : Full T) : disjointRank T = Fintype.card W ∧
    borderRank T ≤ essentialRank T ∧ (essentialRank T : ℝ) ≤ tariff (univ : Finset I) (Fintype.card W) := by
  obtain ⟨U,A,e,split,ready⟩ := normalized h
  obtain ⟨t,w,le,eq⟩ := solve split ready
  rw [rank_one] at le
  have hu : Presents U clear t := by
    refine ⟨w,?_⟩
    intro p hp u v
    simpa [place] using eq p hp u v
  refine ⟨h.eq,border_le T,le_trans ?_ le⟩
  have ht : Presents T clear t := e.symm ▸ hu.right A
  exact_mod_cast (show essentialRank T ≤ t from Nat.find_min' (exists_presentation T) ht)

end Anchor.Multi
end
