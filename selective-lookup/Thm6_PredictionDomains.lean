module

public import Thm6_Loss
public import CubeCount

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm6
open Finset
open scoped Classical
noncomputable section

variable {b B k : ℕ}

/-- Charge the two constant functions once. Every other gate function uses a
wire, irrespective of the number of nullary gates in the circuit. -/
theorem conditions_card_wires (C : Circuit b B 6) (hs : Shape k C) (ht : TwoFunctions C) :
    (conditions C).card ≤ 4 * (1 + totalWires C) := by
  let F := fun j i => univ.image fun Y : Word b → Bool => fun x => C.vals (Y,x) 6 j i
  let K := univ.image fun v : Bool => fun _ : Fin B → Word b => v
  let G := fun j i => if j < 5 then F j i \ K else ∅
  have hK : K.card ≤ 2 := card_image_le.trans (by simp)
  have hF (j i : ℕ) (hj : j < 5) (hi : i < C.width j) : (F j i).card ≤ 2 := by
    obtain ⟨f,g,h⟩ := ht j hj i hi
    have sub : F j i ⊆ {f,g} := by
      intro u hu
      obtain ⟨Y,-,rfl⟩ := mem_image.mp hu
      simpa only [mem_insert,mem_singleton] using h Y
    exact (card_le_card sub).trans card_le_two
  have h0 : ((range (C.width 0)).biUnion (F 0)).card ≤
      (∑ i ∈ range (C.width 0), (C.bottom i).lits.length) * 2 := by
    rw [sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
    rw [hs.literal i (mem_range.mp hi), one_mul]
    exact hF _ _ (by decide) (mem_range.mp hi)
  have h1 : ((Icc 1 5).biUnion fun j => (range (C.width j)).biUnion (G j)).card ≤
      (∑ j ∈ Icc 1 5, ∑ i ∈ range (C.width j), (C.upper j i).pins.length) * 2 := by
    rw [sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun j hj => ?_)
    rw [sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
    have hi' := mem_range.mp hi
    by_cases hj' : j < 5
    · rw [show G j i = F j i \ K from ite_eq_left hj']
      by_cases hp : 0 < (C.upper j i).pins.length
      · exact (card_le_card sdiff_subset).trans ((hF j i hj' hi').trans (by omega))
      have sub : F j i ⊆ K := by
        intro f hf
        obtain ⟨Y,-,rfl⟩ := mem_image.mp hf
        refine mem_image.mpr ⟨C.vals (Y,fun _ _ => false) 6 j i,mem_univ _,?_⟩
        funext x
        have eqn := fun z => CubeCount.vals_gate C hs.wf z (mem_Icc.mp hj).1
          (by omega : j < 6) hi'
        exact (eqn _).trans (Eq.trans (congrArg (C.upper j i).rule.val
          (funext fun p => by have := p.isLt; omega)) (eqn _).symm)
      rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty]
      exact Nat.zero_le _
    · simp [G,hj']
  have sub : ((range 5).biUnion fun j => (range (C.width j)).biUnion (F j)) ⊆
      K ∪ ((range (C.width 0)).biUnion (F 0) ∪
        (Icc 1 5).biUnion fun j => (range (C.width j)).biUnion (G j)) := by
    intro f hf
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
    by_cases hz : j = 0
    · subst j; exact mem_union_right _ (mem_union_left _ hf)
    by_cases hc : f ∈ K
    · exact mem_union_left _ hc
    have hj' := mem_range.mp hj
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hf
    refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Icc.mpr (by omega),
      mem_biUnion.mpr ⟨i,hi,?_⟩⟩))
    rw [show G j i = F j i \ K from ite_eq_left hj']
    exact mem_sdiff.mpr ⟨hf,hc⟩
  unfold conditions totalWires
  rw [card_product,card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul_right 2 ((card_le_card sub).trans (card_union_le _ _))).trans
    ((Nat.mul_le_mul_right 2 (Nat.add_le_add hK ((card_union_le _ _).trans
      (Nat.add_le_add h0 h1)))).trans (by omega))

/-- Signed intersections count even domains realized on different tables.
The binomial alphabet size uses wires, not the sum of layer widths. -/
theorem domains_card_wires (C : Circuit b B 6) (hs : Shape k C) (ht : TwoFunctions C)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ) :
    (domains C free pin h).card ≤ ∑ j ∈ range (h+1), (4 * (1 + totalWires C)).choose j := by
  let S := (range (h+1)).biUnion fun j => (conditions C).powersetCard j
  let D := fun Q : Finset (((Fin B → Word b) → Bool) × Bool) =>
    (cube free pin).filter fun x => ∀ q ∈ Q, q.1 x = q.2
  have sub : domains C free pin h ⊆ S.image D := by
    intro A hA
    obtain ⟨Y,ps,hv,hl,rfl⟩ := (mem_filter.mp hA).2
    let sign := fun p : Probe => ((fun x => C.vals (Y,x) 6 p.1 p.2.1),p.2.2)
    let Q := ps.toFinset.image sign
    have hQ : Q.card ≤ h := card_image_le.trans (ps.toFinset_card_le.trans hl)
    refine mem_image.mpr ⟨Q,mem_biUnion.mpr ⟨Q.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨?_,rfl⟩⟩,?_⟩
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hl',hi⟩ := hv p (List.mem_toFinset.mp hp)
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨p.1,mem_range.mpr hl',mem_biUnion.mpr
        ⟨p.2.1,mem_range.mpr hi,mem_image.mpr ⟨Y,mem_univ _,rfl⟩⟩⟩,mem_univ _⟩
    · ext x
      simp only [D,Q,pathDomain,mem_filter,forall_mem_image,List.mem_toFinset,sign]
  refine (card_le_card sub).trans (card_image_le.trans (card_biUnion_le.trans ?_))
  refine sum_le_sum fun j _ => ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose j (conditions_card_wires C hs ht)

private lemma intersection_bound (n h : ℕ) :
    ∑ j ∈ range (h+1), n.choose j ≤ (n+1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,pow_succ,mul_add,mul_one,add_comm (_ * n)]
    refine Nat.add_le_add ih ((Nat.choose_le_pow n (h+1)).trans ?_)
    rw [pow_succ]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by omega) h)

/-- One sublinear bound simultaneously for every sampling scale and restriction. -/
theorem domains_loss_wires {r h : ℕ} (hb : 1 ≤ b) (C : Circuit b B 6) (hs : Shape k C)
    (ht : TwoFunctions C) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    {Cw Ch : ℝ} (hw : 0 < Cw) (hc : 0 < Ch) (hwires : (totalWires C : ℝ) ≤ Cw * 2^b)
    (hh : (h : ℝ) ≤ Ch * 2^(b-r) * Real.logb 2 b / (b : ℝ)^4) :
    Real.log (domains C free pin h).card ≤ domainLoss (1+Cw) Ch b := by
  have hp : (0 : ℝ) < (domains C free pin h).card := by
    exact_mod_cast (domains_nonempty C free pin h).card_pos
  have hcard := (domains_card_wires C hs ht free pin h).trans (intersection_bound _ _)
  have hd := Real.log_le_log hp (Nat.cast_le.mpr hcard)
  push_cast at hd
  rw [Real.log_pow] at hd
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (0 : ℝ) < b := by linarith
  have hlog : Real.logb 2 b ≤ b := by
    have hbM : (b : ℝ) ≤ (2 : ℝ)^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    have h' := Real.logb_le_logb_of_le one_lt_two hb' hbM
    rwa [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)] at h'
  have hprobe : (h : ℝ) * (b : ℝ)^2 ≤ Ch * 2^b := by
    rw [le_div_iff₀ (by positivity)] at hh
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (b : ℝ)^2 by positivity)
    calc
      _ = (h : ℝ) * (b : ℝ)^4 := by ring
      _ ≤ _ := hh
      _ ≤ Ch * 2^(b-r) * (b : ℝ)^2 :=
        mul_le_mul_of_nonneg_left (hlog.trans (by nlinarith)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ one_le_two (Nat.sub_le b r)) hc.le) (by positivity)
  have halph : Real.log (4 * (1 + (totalWires C : ℝ)) + 1) ≤ (4 * (1+Cw) + Real.log 2) * b := by
    have hM : (1 : ℝ) ≤ 2^b := one_le_pow₀ one_le_two
    have hl := Real.log_le_log (by positivity)
      (show 4 * (1 + (totalWires C : ℝ)) + 1 ≤ (4 * (1+Cw) + 1) * 2^b by linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < 4 * (1+Cw) + 1 by positivity)]
  refine hd.trans ((mul_le_mul_of_nonneg_left halph (Nat.cast_nonneg h)).trans ?_)
  unfold domainLoss
  rw [le_div_iff₀ hb']
  have hl := Real.log_pos one_lt_two
  linarith only [mul_le_mul_of_nonneg_right hprobe (show 0 ≤ 4 * (1+Cw) + Real.log 2 by positivity)]

#print axioms conditions_card_wires
#print axioms domains_card_wires
#print axioms domains_loss_wires
end
end SelectiveLookup.Thm6
