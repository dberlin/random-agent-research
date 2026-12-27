module

public import Thm12_Quad

/-! # Theorem 12: the unprobed quadratic obstruction

Group terms by their surviving square-free monomial. Repeated indices give a
linear term, and pinned coordinates go into the coefficient. -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset
open scoped Classical
noncomputable section
variable {b B : ℕ}

private def supports (F : Finset (Fin B × Fin b)) :=
  F.powersetCard 0 ∪ F.powersetCard 1 ∪ F.powersetCard 2

private lemma support_mem (F : Finset (Fin B × Fin b)) (S : Finset (Fin B × Fin b))
    (hs : S.card ≤ 2) : S ∩ F ∈ supports F := by
  have h := (card_le_card (inter_subset_left (s₁ := S) (s₂ := F))).trans hs
  have hsub : S ∩ F ⊆ F := inter_subset_right
  simp only [supports,mem_union,mem_powersetCard,hsub,true_and]
  omega

private lemma support_count (F : Finset (Fin B × Fin b)) :
    (supports F).card ≤ 1 + F.card + F.card.choose 2 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  simp only [card_powersetCard,Nat.choose_zero_right,Nat.choose_one_right,le_refl]

private def mono (S : Finset (Fin B × Fin b)) (x : Fin B → Word b) : ZMod 2 :=
  ∏ p ∈ S, bitZ (x p.1 p.2)

private lemma mono_split (F S : Finset (Fin B × Fin b)) (X x : Fin B → Word b)
    (hx : x ∈ Thm6.cube F X) : mono S x = mono (S \ F) X * mono (S ∩ F) x := by
  unfold mono
  rw [← prod_congr (s₁ := S \ F) (s₂ := S \ F) rfl (show ∀ p ∈ S \ F,
    bitZ (x p.1 p.2) = bitZ (X p.1 p.2) from fun p hp =>
      congrArg bitZ ((mem_filter.mp hx).2 p (mem_sdiff.mp hp).2))]
  have hu : S \ F ∪ S ∩ F = S := by ext p; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have hd : Disjoint (S \ F) (S ∩ F) := by
    rw [disjoint_left]; intro p hp hp'; exact (mem_sdiff.mp hp).2 (mem_inter.mp hp').2
  rw [← prod_union hd,hu]

private def realized (F : Finset (Fin B × Fin b)) (X : Fin B → Word b)
    (f : (Fin B → Word b) → ZMod 2) : Prop :=
  ∃ c : ↥(supports F) → ZMod 2, ∀ x ∈ Thm6.cube F X, f x = ∑ s, c s * mono s.val x

private lemma realized_single (F : Finset (Fin B × Fin b)) (X : Fin B → Word b)
    (S : Finset (Fin B × Fin b)) (hs : S.card ≤ 2) (a : ZMod 2) :
    realized F X (fun x => a * mono S x) := by
  let s : ↥(supports F) := ⟨S ∩ F,support_mem F S hs⟩
  refine ⟨fun t => if s = t then a * mono (S \ F) X else 0, fun x hx => ?_⟩
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [mono_split F S X x hx,mul_assoc]

private lemma realized_sum {ι : Type} [Fintype ι] {F : Finset (Fin B × Fin b)} {X : Fin B → Word b}
    {f : ι → (Fin B → Word b) → ZMod 2} (hf : ∀ i, realized F X (f i)) :
    realized F X (fun x => ∑ i, f i x) := by
  unfold realized at *
  choose c hc using hf
  refine ⟨fun s => ∑ i, c i s,fun x hx => ?_⟩
  simp only [fun i => hc i x hx,sum_mul]
  exact sum_comm

private lemma realized_add {F : Finset (Fin B × Fin b)} {X : Fin B → Word b}
    {f g : (Fin B → Word b) → ZMod 2} (hf : realized F X f) (hg : realized F X g) :
    realized F X (fun x => f x + g x) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨fun s => c s + d s,fun x hx => ?_⟩
  simp only [add_mul,sum_add_distrib,hc x hx,hd x hx]

private lemma quadratic_realized (C : Circuit b B 5) (hC : QuadraticInAddr C)
    (F : Finset (Fin B × Fin b)) (X : Fin B → Word b) (Y : Word b → Bool) :
    realized F X (fun x => bitZ (C.eval (Y,x))) := by
  obtain ⟨a,u,v,h⟩ := hC Y
  simp only [h]
  apply realized_add
  · apply realized_add
    · simpa [mono] using realized_single F X ∅ (by simp) a
    · apply realized_sum; intro p
      simpa [mono] using realized_single F X {p} (by simp) (u p)
  apply realized_sum; intro p
  apply realized_sum; intro q
  have hs : ({p,q} : Finset (Fin B × Fin b)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have he (x : Fin B → Word b) : bitZ (x p.1 p.2) * bitZ (x q.1 q.2) = mono {p,q} x := by
    by_cases hp : p = q
    · subst q; cases hx : x p.1 p.2 <;> simp [mono,hx]
    · simp [mono,hp]
  simp only [mul_assoc,he]
  exact realized_single F X {p,q} hs (v p q)

/-- Every quadratic sign on a pinned cube has an exact zero-probe description
from a common list of size at most `2^(1+a+binom(a,2))`. -/
theorem quadratic_no_probe (C : Circuit b B 5) (hC : QuadraticInAddr C)
    (F : Finset (Fin B × Fin b)) (X : Fin B → Word b) :
    ∃ P : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool)),
      P.card ≤ 2^(1 + F.card + F.card.choose 2) ∧ ∀ Y, Selects C F X 0 P (1/2) Y := by
  let pred := fun (c : ↥(supports F) → ZMod 2) (x : Fin B → Word b) =>
    decide ((∑ s, c s * mono s.val x) = 1)
  let P := univ.image (fun c => (Thm6.cube F X, pred c))
  refine ⟨P,card_image_le.trans ?_,fun Y => ?_⟩
  · rw [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (support_count F)
  obtain ⟨c,hc⟩ := quadratic_realized C hC F X Y
  refine ⟨.leaf (pred c), trivial, le_rfl, ?_, ?_⟩
  · intro p hp _
    simp only [Thm6.PTree.leaves,List.mem_singleton] at hp
    subst p
    simpa [pathDomain] using (show (Thm6.cube F X,pred c) ∈ P from mem_image_of_mem _ (mem_univ c))
  · have hpred (x : Fin B → Word b) (hx : x ∈ Thm6.cube F X) : pred c x = C.eval (Y,x) := by
      unfold pred; rw [← hc x hx]
      change decide (bitZ (C.eval (Y,x)) = 1) = C.eval (Y,x)
      cases C.eval (Y,x) <;> simp
    rw [show (1/2 + 1/2 : ℝ) = 1 by norm_num, one_mul]
    exact Nat.cast_le.mpr (card_le_card (fun x hx => mem_filter.mpr ⟨hx,hpred x hx⟩))

#print axioms quadratic_no_probe
end
end SelectiveLookup.Thm12
