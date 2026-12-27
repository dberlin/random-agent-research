module

public import LayerAtom

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge
open scoped BigOperators

variable {I : Type*} [DecidableEq I] [Fintype I] {A B : Finset I} {j r a : ℕ}

/-- One formula covers both the mixed example and the pure top tail. -/
theorem atom_test (hd : Disjoint A B) (hr : 0 < r) (hj : j ≤ a+r) (p : Finset I → Prop)
    [DecidablePred p] :
    (∑ R : Finset I with p R ∧ j ≤ R.card, w (atom A B r a) R) =
      (if j ≤ a then (((B.powersetCard a).filter p).card:ℝ) / B.card.choose a else 0) +
      (∑ S ∈ A.powersetCard r, (((B.powersetCard a).filter fun T => p (S ∪ T)).card:ℝ)) /
        ((B.card.choose a:ℝ) * (A.card.choose r:ℝ)^2) := by
  let f (S : Finset I) : ℝ := if p S ∧ j ≤ S.card then 1 else 0
  have he : (∑ R : Finset I with p R ∧ j ≤ R.card, w (atom A B r a) R) =
      ∑ R, f R * w (atom A B r a) R := by simp [f,sum_filter]
  rw [he,atom_sum hd hr]
  congr 1
  · have he' (T) (hT : T ∈ B.powersetCard a) : f T = if j ≤ a then (if p T then 1 else 0) else 0 := by
      unfold f; rw [(mem_powersetCard.mp hT).2]; split_ifs <;> grind
    rw [sum_congr rfl he']
    split <;> simp
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have he' (T) (hT : T ∈ B.powersetCard a) : f (S ∪ T) = if p (S ∪ T) then 1 else 0 := by
    have hc := card_union_of_disjoint (hd.mono (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hT).1)
    rw [(mem_powersetCard.mp hS).2,(mem_powersetCard.mp hT).2,Nat.add_comm] at hc
    simp [f,hc,hj]
  rw [sum_congr rfl he',← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem atom_scale (hd : Disjoint A B) (hr : 0 < r) (hra : r ≤ A.card) (ha : a ≤ B.card)
    (hj : j ≤ a+r) : tail (atom A B r a) j (a+r) ^ 2 =
      (if j ≤ a then 1 else 0) + 1/(A.card.choose r:ℝ) := by
  have h₁ : (0:ℝ) < B.card.choose a := by exact_mod_cast Nat.choose_pos ha
  have h₂ : (0:ℝ) < A.card.choose r := by exact_mod_cast Nat.choose_pos hra
  rw [tail_eq (atom_poly ..)]
  have he := atom_test hd hr hj (fun _ => True)
  simp only [true_and,filter_true, sum_const,card_powersetCard,nsmul_eq_mul,div_self h₁.ne'] at he
  rw [he]; field_simp

theorem atom_old (hd : Disjoint A B) (hr : 0 < r) (hra : r ≤ A.card) (ha : a ≤ B.card)
    (hj : j ≤ a+r) {i : I} (hi : i ∈ A) :
    site (atom A B r a) j i = r / ((A.card:ℝ) * A.card.choose r) := by
  have h₁ : (0:ℝ) < B.card.choose a := by exact_mod_cast Nat.choose_pos ha
  have h₂ : (0:ℝ) < A.card.choose r := by exact_mod_cast Nat.choose_pos hra
  have h₃ : (0:ℝ) < A.card := by exact_mod_cast hr.trans_le hra
  have hn (T) (ht : T ∈ B.powersetCard a) : i ∉ T := notMem_mono (mem_powersetCard.mp ht).1 (disjoint_left.mp hd hi)
  have hzero : (B.powersetCard a).filter (fun T => i ∈ T) = ∅ := filter_eq_empty_iff.mpr hn
  have he (S : Finset I) : (((B.powersetCard a).filter (fun T => i ∈ S ∪ T)).card:ℝ) =
      if i ∈ S then (B.card.choose a:ℝ) else 0 := by
    by_cases hs : i ∈ S <;> simp [hs,hzero]
  rw [site,atom_test hd hr hj (fun T => i ∈ T),hzero]
  simp only [card_empty,Nat.cast_zero,zero_div,ite_self,zero_add,he,← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (A.card:ℝ) * ((A.powersetCard r).filter fun S => i ∈ S).card = r * (A.card.choose r:ℝ) := by
    exact_mod_cast hits_ratio A r i hi
  field_simp
  linarith only [hc]

theorem atom_fresh (hd : Disjoint A B) (hr : 0 < r) (hra : r ≤ A.card) (ha : a ≤ B.card)
    (hj : j ≤ a+r) {i : I} (hi : i ∉ A) :
    site (atom A B r a) j i = (if i ∈ B then (a:ℝ) / B.card else 0) * tail (atom A B r a) j (a+r)^2 := by
  have h₁ : (0:ℝ) < B.card.choose a := by exact_mod_cast Nat.choose_pos ha
  have h₂ : (0:ℝ) < A.card.choose r := by exact_mod_cast Nat.choose_pos hra
  have he (S) (hS : S ∈ A.powersetCard r) : (((B.powersetCard a).filter (fun T => i ∈ S ∪ T)).card:ℝ) =
      (((B.powersetCard a).filter (fun T => i ∈ T)).card:ℝ) := by
    simp [notMem_mono (mem_powersetCard.mp hS).1 hi]
  rw [site,atom_test hd hr hj (fun T => i ∈ T),atom_scale hd hr hra ha hj,sum_congr rfl he,
    sum_const,nsmul_eq_mul,card_powersetCard]
  by_cases hb : i ∈ B
  · have h₃ : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨i,hb⟩)
    have hc : (B.card:ℝ) * ((B.powersetCard a).filter fun T => i ∈ T).card = a * (B.card.choose a:ℝ) := by
      exact_mod_cast hits_ratio B a i hb
    rw [ite_eq_left hb,← mul_div_cancel_left₀ (↑((B.powersetCard a).filter fun T => i ∈ T).card:ℝ) h₃.ne',hc]
    split <;> field_simp
    ring
  simp [hb,faceHit]

end Layer
#print axioms Layer.atom_old
#print axioms Layer.atom_fresh
