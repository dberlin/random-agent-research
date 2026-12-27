module

public import MultiAnchorProjector

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {I W F : Type*} {n : I → ℕ} [Field F] {s : Finset I} {i : I}
    {T U : Tensor n W F} {a b : ℝ}

def Paid (s : Finset I) (T : Tensor n W F) (a : ℝ) :=
  ∃ (t : ℕ) (w : Fin t → Term n W F), (t : ℝ) ≤ a ∧
    ∀ p, clear p → ∀ u v, T p u v = ∑ l, (w l).eval s p u v

theorem Paid.congr (h : Paid s T a) (e : ∀ p, clear p → T p = U p) : Paid s U a := by
  obtain ⟨t,w,b,eq⟩ := h
  exact ⟨t,w,b,fun p hp u v => by rw [← e p hp,eq p hp]⟩

theorem Paid.mono (h : Paid s T a) (le : a ≤ b) : Paid s T b := by
  obtain ⟨t,w,c,e⟩ := h
  exact ⟨t,w,c.trans le,e⟩

theorem Paid.of_index {J : Type*} [Fintype J] (w : J → Term n W F) (le : (Fintype.card J : ℝ) ≤ a)
    (e : ∀ p, clear p → ∀ u v, T p u v = ∑ l, (w l).eval s p u v) : Paid s T a := by
  let q := (Fintype.equivFin J).symm
  exact ⟨_,w ∘ q,le,fun p hp u v => (e p hp u v).trans (Equiv.sum_comp q
    (fun l => (w l).eval s p u v)).symm⟩

theorem Paid.add (h : Paid s T a) (k : Paid s U b) : Paid s (T + U) (a+b) := by
  obtain ⟨t,w,c,e⟩ := h
  obtain ⟨r,v,d,f⟩ := k
  apply Paid.of_index (Sum.elim w v)
  · simpa using add_le_add c d
  intro p hp u y
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Matrix.add_apply,e p hp,f p hp]

theorem Paid.zero : Paid s (0 : Tensor n W F) 0 :=
  ⟨0,Fin.elim0,by simp,by simp⟩

theorem Paid.sum {J : Type*} [Fintype J] {T : J → Tensor n W F} {c : J → ℝ}
    (h : ∀ j, Paid s (T j) (c j)) : Paid s (∑ j, T j) (∑ j, c j) := by
  suffices ∀ q : Finset J, Paid s (∑ j ∈ q, T j) (∑ j ∈ q, c j) from this univ
  intro q
  induction q using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero
  | insert j q hj ih => rw [sum_insert hj,sum_insert hj]; exact (h j).add ih

variable [DecidableEq I]

theorem Paid.adjoin (hi : i ∉ s) (h : Paid s T a) (x y : Option (Fin (n i)) → F) :
    Paid (insert i s) (fun p => (x (p.1 i) * y (p.2 i)) • T p) a := by
  obtain ⟨t,w,c,e⟩ := h
  refine ⟨t,fun l => {w l with a := Function.update (w l).a i x, b := Function.update (w l).b i y},c,?_⟩
  intro p hp u v
  simp only [Matrix.smul_apply,smul_eq_mul,e p hp,mul_sum]
  apply sum_congr rfl; intro l _
  simp only [Term.eval,prod_insert hi,Function.update_self,← mul_assoc]
  have eq : (∏ j ∈ s, Function.update (w l).a i x j (p.1 j) * Function.update (w l).b i y j (p.2 j)) =
      ∏ j ∈ s, (w l).a j (p.1 j) * (w l).b j (p.2 j) := by
    apply prod_congr rfl; intro j hj
    simp [show j ≠ i from fun h => hi (h ▸ hj)]
  rw [eq]

variable [Fintype W] [DecidableEq W]

def layer (T : Tensor n W F) (s : Finset I) (P : Matrix W W F) (i : I)
    (M : Array (Fin (n i)) W F) : Tensor n W F := fun p => P * M (p.1 i) (p.2 i) * T (place s p)

theorem spectral_price (hi : i ∉ s) (P : Matrix W W F) (B : Frame W F) (S : Finset W)
    (e : P = mask B S) (f : W → Fin (n i) → F)
    (ih : ∀ q : Pat S f, Paid s (fun p => mask B (part S f q) * T (place s p))
      (tariff s (part S f q).card))
    (x y : Option (Fin (n i)) → (Fin (n i) → F) → F) (skip : (Fin (n i) → F) → Prop)
    (zero : ∀ q, skip q → ∀ a b, x a q * y b q = 0) :
    Paid (insert i s) (layer T s P i (fun a b => B.op (fun l => x a (f l) * y b (f l))))
      (∑ q : Pat S f, if skip q.val then 0 else tariff s (part S f q).card) := by
  let term (q : Pat S f) : Tensor n W F := fun p => (x (p.1 i) q.val * y (p.2 i) q.val) •
    (mask B (part S f q) * T (place s p))
  have pay (q : Pat S f) : Paid (insert i s) (term q) (if skip q.val then 0 else tariff s (part S f q).card) := by
    split
    · rename_i h
      apply Paid.zero.congr; intros; simp [term,zero _ h]
    · exact (ih q).adjoin hi (fun a => x a q.val) (fun b => y b q.val)
  apply (Paid.sum pay).congr
  intro p _
  simp only [Finset.sum_apply,term,layer,← Matrix.smul_mul,← Matrix.sum_mul]
  congr 1
  rw [e,mask,← Frame.mul]
  ext u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mask_entry,mul_sum,Frame.entry]
  let val (l) := x (p.1 i) (f l) * y (p.2 i) (f l) * (B.C u l * B.D l v)
  calc
    _ = ∑ q : Pat S f, ∑ l ∈ part S f q, val l := by
      apply sum_congr rfl; intro q _
      apply sum_congr rfl; intro l hl
      simp only [val,(mem_filter.mp hl).2]
    _ = _ := by rw [parts_sum]; simp [val,ite_mul,mul_assoc]

end Anchor.Multi
end
