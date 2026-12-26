module

public import BoxProjection
public import MonomialCover
import Mathlib.GroupTheory.Index

@[expose] public section
noncomputable section
namespace SliceCore.Rect.Phase
open Classical Finset Block Block.Rectangular
open scoped ComplexOrder

variable {I F : Type} {V : I → Type} [Field F] {r : ℕ}

/-- A system of homogeneous equations on one vector. The equations may be
dependent, so only the upper bound on the size of the image is used. -/
private theorem kernel_bound [Fintype F] {W : Type} [AddCommGroup W] [Fintype W]
    (J : Finset (Fin r)) (L : W →+ (J → F)) :
    (Fintype.card W : ℝ) ≤ (Fintype.card F : ℝ) ^ J.card *
      ∑ u : W, if L u = 0 then (1 : ℝ) else 0 := by
  have eq := AddSubgroup.card_ker_mul_card_range L
  simp only [Nat.card_eq_fintype_card] at eq
  have le := Fintype.card_le_of_injective (fun v : L.range => v.val) Subtype.val_injective
  rw [Fintype.card_fun, Fintype.card_coe] at le
  have ker : Fintype.card L.ker = #{u | L u = 0} := Fintype.card_subtype (fun u => L u = 0)
  rw [sum_boole, ← ker, mul_comm]
  exact_mod_cast eq.symm.trans_le (Nat.mul_le_mul_left _ le)

private def hits (g : Fin r → Inputs V F → F) (J : Finset (Fin r)) (x : Inputs V F) : ℝ :=
  if ∀ j ∈ J, g j x = 0 then 1 else 0

/-- Conditional on all other slots, the previously imposed equations are
unchanged and the new ones form an additive map into one field copy per term. -/
private theorem expose [Fintype F] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (g : Fin r → Inputs V F → F) (J K : Finset (Fin r)) (i : I) (x : Inputs V F)
    (old : ∀ j ∈ K, ∀ u, g j (Function.update x i u) = g j x)
    (add : ∀ j ∈ J \ K, ∀ u v, g j (Function.update x i (u + v)) =
      g j (Function.update x i u) + g j (Function.update x i v)) :
    (Fintype.card (V i → F) : ℝ) * hits g K x ≤ (Fintype.card F : ℝ) ^ (J \ K).card *
      ∑ u, hits g J (Function.update x i u) := by
  by_cases hx : ∀ j ∈ K, g j x = 0
  · let L : (V i → F) →+ ((↥(J \ K)) → F) :=
      AddMonoidHom.mk' (fun u j => g j (Function.update x i u))
        (fun u v => funext fun j => add j j.property u v)
    rw [hits, ite_eq_left hx, mul_one]
    refine (kernel_bound (J \ K) L).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
    intro u _
    by_cases h : L u = 0
    · have good : ∀ j ∈ J, g j (Function.update x i u) = 0 := by
        intro j hj
        by_cases hk : j ∈ K
        · exact (old j hk u).trans (hx j hk)
        · exact congrFun h ⟨j, mem_sdiff.mpr ⟨hj,hk⟩⟩
      rw [ite_eq_left h, hits, ite_eq_left good]
    · rw [ite_eq_right h, hits]; split <;> simp
  · rw [hits, ite_eq_right hx, mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by unfold hits; split <;> simp)

variable [Fintype I] [∀ i, Fintype (V i)]

/-- Simultaneous zero count for equations with different nonempty supports.
Induction on exposed slots charges each equation only at its last slot. -/
theorem simultaneous_zeros [Fintype F] [∀ i, DecidableEq (V i)]
    (g : Fin r → Inputs V F → F) (D : Fin r → Finset I)
    (ne : ∀ j, (D j).Nonempty)
    (away : ∀ j i, i ∉ D j → ∀ x u, g j (Function.update x i u) = g j x)
    (add : ∀ j i, i ∈ D j → ∀ x u v, g j (Function.update x i (u + v)) =
      g j (Function.update x i u) + g j (Function.update x i v)) :
    (Fintype.card (Inputs V F) : ℝ) ≤ (Fintype.card F : ℝ) ^ r *
      ∑ x, if ∀ j, g j x = 0 then (1 : ℝ) else 0 := by
  suffices h : ∀ (S : Finset I) (J : Finset (Fin r)), (∀ j ∈ J, D j ⊆ S) →
      (Fintype.card (Inputs V F) : ℝ) ≤ (Fintype.card F : ℝ) ^ J.card *
        ∑ x, hits g J x by
    simpa [hits] using h univ univ (fun _ _ => subset_univ _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro J sub
    have h : J = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      (ne j).ne_empty (subset_empty.mp (sub j hj))
    simp [h, hits]
  | @insert i S _ ih =>
    intro J sub
    let K := J.filter fun j => i ∉ D j
    have ks : ∀ j ∈ K, D j ⊆ S := by
      intro j hj a ha
      obtain ⟨h, hn⟩ := mem_filter.mp hj
      exact (mem_insert.mp (sub j h ha)).resolve_left fun e => hn (e ▸ ha)
    have fresh : ∀ j ∈ J \ K, i ∈ D j := by
      intro j hj
      obtain ⟨h, hn⟩ := mem_sdiff.mp hj
      exact of_not_not fun no => hn (mem_filter.mpr ⟨h,no⟩)
    let swap : Inputs V F × (V i → F) ≃ Inputs V F × (V i → F) :=
      Equiv.mk (fun p => (Function.update p.1 i p.2, p.1 i))
        (fun p => (Function.update p.1 i p.2, p.1 i))
        (by rintro ⟨x,u⟩; simp) (by rintro ⟨x,u⟩; simp)
    have changeSlot := Fintype.sum_equiv swap
      (fun p => hits g J (Function.update p.1 i p.2)) (fun p => hits g J p.1) (fun _ => rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at changeSlot
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at changeSlot
    have step := sum_le_sum (s := univ) fun x _ => expose g J K i x
      (fun j hj => away j i (mem_filter.mp hj).2 x)
      (fun j hj => add j i (fresh j hj) x)
    rw [← mul_sum, ← mul_sum, changeSlot, mul_left_comm ((Fintype.card F : ℝ) ^ _)] at step
    have less := le_of_mul_le_mul_left step (by positivity)
    refine (ih K ks).trans ?_
    rw [← card_sdiff_add_card_eq_card (show K ⊆ J from filter_subset _ _),
      pow_add, mul_comm (_ ^ (J \ K).card), mul_assoc]
    exact mul_le_mul_of_nonneg_left less (by positivity)

/-- Evaluate only the selected block, using a fixed tuple to fill the unused
coefficient indices. Its values outside the block do not affect the result. -/
private def blockForm (B : Finset I) (y₀ : ∀ i, V i) (f : (∀ i, V i) → F)
    (x : Inputs V F) : F :=
  let e := Equiv.piEquivPiSubtypeProd (· ∈ B) V
  ∑ t, let y := e.symm (t, (e y₀).2)
       f y * ∏ i ∈ B, x i (y i)

omit [Fintype I] in
private theorem block_away (B : Finset I) (y₀ : ∀ i, V i) (f : (∀ i, V i) → F)
    (i : I) (hi : i ∉ B) (x : Inputs V F) (u : V i → F) :
    blockForm B y₀ f (Function.update x i u) = blockForm B y₀ f x := by
  apply sum_congr rfl
  intro t _
  dsimp only
  congr 1
  apply prod_congr rfl
  intro a ha
  rw [Function.update_of_ne (show a ≠ i from fun e => hi (e ▸ ha))]

omit [Fintype I] in
private theorem block_add (B : Finset I) (y₀ : ∀ i, V i) (f : (∀ i, V i) → F)
    (i : I) (hi : i ∈ B) (x : Inputs V F) (u v : V i → F) :
    blockForm B y₀ f (Function.update x i (u + v)) =
      blockForm B y₀ f (Function.update x i u) + blockForm B y₀ f (Function.update x i v) := by
  have split (y : ∀ i, V i) (w : V i → F) :
      (∏ a ∈ B, Function.update x i w a (y a)) =
        (∏ a ∈ B.erase i, x a (y a)) * w (y i) := by
    rw [← prod_erase_mul B _ hi, Function.update_self]
    exact congrArg (· * w (y i)) (prod_congr rfl fun a ha => by
      rw [Function.update_of_ne (mem_erase.mp ha).1])
  simp only [blockForm, split, Pi.add_apply, mul_add, sum_add_distrib]

/-- Split the actual coefficient sum: one non-output block and the product
of all remaining blocks, with no assumption that the cut is fixed across terms. -/
private theorem orient (o : I) (y₀ : ∀ i, V i) (p : Pattern I) (hp : 1 < p.parts.card)
    (f : Finset I → (∀ i, V i) → F)
    (dep : ∀ B ∈ p.parts, ∀ y z, (∀ i ∈ B, y i = z i) → f B y = f B z) :
    ∃ B : Finset I, B.Nonempty ∧ o ∉ B ∧ ∀ x : Inputs V F,
      blockForm B y₀ (f B) x = 0 → eval (fun y => ∏ D ∈ p.parts, f D y) x = 0 := by
  obtain ⟨O, _, unique⟩ := p.unique o
  obtain ⟨B,hB,diff⟩ := exists_mem_ne hp O
  refine ⟨B, p.nonempty B hB, fun h => diff (unique _ ⟨hB,h⟩), ?_⟩
  intro x zero
  let e := Equiv.piEquivPiSubtypeProd (· ∈ B) V
  let a := fun y : ∀ i, V i => f B y * ∏ i ∈ B, x i (y i)
  let b := fun y : ∀ i, V i => (∏ D ∈ p.parts.erase B, f D y) * ∏ i ∈ univ \ B, x i (y i)
  let u := fun t => a (e.symm (t, (e y₀).2))
  let v := fun t => b (e.symm ((e y₀).1, t))
  have da (y z : ∀ i, V i) (h : ∀ i ∈ B, y i = z i) : a y = a z :=
    congrArg₂ (· * ·) (dep B hB y z h) (prod_congr rfl fun i hi => by rw [h i hi])
  have db (y z : ∀ i, V i) (h : ∀ i ∉ B, y i = z i) : b y = b z := by
    apply congrArg₂ (· * ·)
    · apply prod_congr rfl
      intro D hD
      obtain ⟨ne,mem⟩ := mem_erase.mp hD
      exact dep D mem y z fun i hi => h i fun h' =>
        ne ((p.unique i).unique ⟨mem,hi⟩ ⟨hB,h'⟩)
    · exact prod_congr rfl fun i hi => by rw [h i (mem_sdiff.mp hi).2]
  calc
    _ = ∑ t, u t.1 * v t.2 := Fintype.sum_equiv e _ _ fun y => by
      have ha : a y = u (e y).1 := da _ _ fun i hi => by simp [e, Equiv.piEquivPiSubtypeProd, hi]
      have hb : b y = v (e y).2 := db _ _ fun i hi => by simp [e, Equiv.piEquivPiSubtypeProd, hi]
      rw [← ha, ← hb, mul_comm (a y)]
      unfold a b
      rw [mul_mul_mul_comm, prod_erase_mul _ (fun D => f D y) hB, prod_sdiff (subset_univ B)]
    _ = (∑ t, u t) * ∑ t, v t := by rw [Fintype.sum_prod_type, sum_mul]; simp only [mul_sum]
    _ = 0 := by rw [show (∑ t, u t) = 0 from zero, zero_mul]

variable [Fintype F] [∀ i, DecidableEq (V i)] (χ : AddChar F ℂ) (T : (∀ i, V i) → F)

/-- A presentation by `r` proper partitions forces bias at least `|F|⁻ʳ`.
The last slot may be any slot, and the character need not be nontrivial. -/
theorem bias_of_realizes (o : I) {p : Fin r → Pattern I}
    (proper : ∀ j, 1 < (p j).parts.card) (h : Block.Rectangular.Realizes T p) :
    Complex.ofReal ((Fintype.card F : ℝ) ^ (-(r : ℝ))) ≤ bias χ T := by
  rw [bias_probability χ T o, Complex.real_le_real, Real.rpow_neg (by positivity),
    Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity), mul_comm, ← mul_div_assoc,
    le_div_iff₀ (by positivity), one_mul]
  cases isEmpty_or_nonempty (∀ i, V i) with
  | inl empty =>
    have all (x : Inputs V F) : slotChar χ T o x = 0 := by
      ext u
      change χ (eval _ _) = 1
      simp [eval]
    simp only [all, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
    apply le_mul_of_one_le_left (by positivity)
    exact one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))
  | inr nonempty =>
    obtain ⟨y₀⟩ := nonempty
    obtain ⟨f,dep,eq⟩ := h
    choose D ne away kill using fun j => orient o y₀ (p j) (proper j) (f j) (dep j)
    let g := fun j => blockForm (D j) y₀ (f j (D j))
    refine (simultaneous_zeros g D ne (fun j => block_away _ _ _) (fun j => block_add _ _ _)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
    intro x _
    by_cases hx : ∀ j, g j x = 0
    · have trivial : slotChar χ T o x = 0 := by
        ext u
        change χ (eval T (Function.update x o u)) = 1
        have total : eval T (Function.update x o u) =
            ∑ j, eval (fun y => ∏ B ∈ (p j).parts, f j B y) (Function.update x o u) := by
          unfold eval
          rw [sum_comm (s := (univ : Finset (Fin r)))]
          simp only [eq, sum_mul]
        rw [total, sum_eq_zero (fun j _ =>
          kill j _ ((block_away _ _ _ o (away j) x u).trans (hx j))), χ.map_zero_eq_one]
      rw [ite_eq_left hx, ite_eq_left trivial]
    · rw [ite_eq_right hx]; split <;> simp

/-- The rank is the existing minimum over all unoriented bipartitions. -/
theorem bias_partitionRank [Nontrivial I] :
    Complex.ofReal ((Fintype.card F : ℝ) ^ (-(Block.Rectangular.rank
      MonomialCover.available T : ℝ))) ≤ bias χ T := by
  obtain ⟨p,ok,h⟩ := ranked MonomialCover.available T
  obtain ⟨o⟩ := (inferInstance : Nonempty I)
  exact bias_of_realizes χ T o (fun j => by rw [show (p j).parts.card = 2 from ok j]; decide) h

/-- The probability that the partial evaluation in slot `o` vanishes as
a functional, not merely at the sampled vector. -/
def zeroProbability (o : I) : ℝ :=
  (∑ x : Inputs V F, if ∀ u, eval T (Function.update x o u) = 0 then (1 : ℝ) else 0) /
    Fintype.card (Inputs V F)

/-- For nonprime fields a character may have nonzero elements in its kernel.
Scaling a nonzero evaluation in the last slot rules out this ambiguity. -/
theorem bias_eq_zeroProbability (hχ : χ ≠ 1) (o : I) :
    bias χ T = Complex.ofReal (zeroProbability T o) := by
  rw [bias_probability χ T o, zeroProbability]
  congr 2
  apply sum_congr rfl
  intro x _
  suffices iff : slotChar χ T o x = 0 ↔ ∀ u, eval T (Function.update x o u) = 0 by
    simp only [iff]
  constructor
  · intro h u
    by_contra hu
    apply hχ
    ext c
    let a := c / eval T (Function.update x o u)
    have scale : eval T (Function.update x o (a • u)) = a * eval T (Function.update x o u) := by
      unfold eval
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [← prod_erase_mul univ (fun i => Function.update x o (a • u) i (y i)) (mem_univ o),
        ← prod_erase_mul univ (fun i => Function.update x o u i (y i)) (mem_univ o),
        Function.update_self, Function.update_self, Pi.smul_apply, smul_eq_mul]
      have same : (∏ i ∈ univ.erase o, Function.update x o (a • u) i (y i)) =
          ∏ i ∈ univ.erase o, Function.update x o u i (y i) :=
        prod_congr rfl fun i hi => by simp only [Function.update_of_ne (mem_erase.mp hi).1]
      rw [same, mul_left_comm _ a, mul_left_comm (T y) a]
    have e : χ (eval T (Function.update x o (a • u))) = 1 := DFunLike.congr_fun h (a • u)
    rw [scale, div_mul_cancel₀ c hu] at e
    exact e
  · intro h
    ext u
    change χ (eval _ _) = 1
    rw [h, χ.map_zero_eq_one]

private theorem character_exists (F : Type) [Field F] [Fintype F] : ∃ χ : AddChar F ℂ, χ ≠ 1 := by
  have : Nontrivial (AddChar F ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  exact exists_ne _

variable [Nontrivial I]

/-- Negative base-field-size logarithm of the zero-functional probability.
The character formula below identifies it for every nontrivial character. -/
def analyticRank : ℝ :=
  -Real.log (zeroProbability T (Classical.choice (inferInstance : Nonempty I))) /
    Real.log (Fintype.card F)

theorem bias_eq_rpow_analyticRank (hχ : χ ≠ 1) :
    bias χ T = Complex.ofReal ((Fintype.card F : ℝ) ^ (-analyticRank T)) := by
  let o := Classical.choice (inferInstance : Nonempty I)
  have le := bias_partitionRank χ T
  rw [bias_eq_zeroProbability χ T hχ o, Complex.real_le_real] at le
  have pos : 0 < zeroProbability T o := lt_of_lt_of_le (by positivity) le
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [bias_eq_zeroProbability χ T hχ o, analyticRank, Real.rpow_def_of_pos (by positivity),
    ← neg_div, neg_neg, mul_div_cancel₀ _ (Real.log_pos hq).ne', Real.exp_log pos]

theorem analyticRank_le_partitionRank :
    analyticRank T ≤ Block.Rectangular.rank MonomialCover.available T := by
  obtain ⟨ψ,hψ⟩ := character_exists F
  have le := bias_partitionRank ψ T
  rw [bias_eq_rpow_analyticRank ψ T hψ, Complex.real_le_real,
    Real.rpow_le_rpow_left_iff (by exact_mod_cast Fintype.one_lt_card (α := F)), neg_le_neg_iff] at le
  exact le

/-- Monotonicity for the smaller input spaces themselves. Use the one-output
law to pass from zero extension to genuine restriction without assuming that
any side of the box is nonempty. -/
theorem analyticRank_onBox_le (S : ∀ i, Finset (V i)) :
    analyticRank (V := fun i => S i) (fun y => T (fun i => y i)) ≤ analyticRank T := by
  obtain ⟨ψ,hψ⟩ := character_exists F
  let B : Fin 1 → (∀ i, V i) → F := fun _ => T
  have eq : JointLaw.bias ψ (joint (masked B S)) 1 = JointLaw.bias ψ (joint (onBox B S)) 1 := by
    rw [← JointLaw.coefficient, ← JointLaw.coefficient, joint_masked_law]
  rw [masked_bias, joint_bias] at eq
  have full : combination B 1 = T := by funext y; simp [combination, dotProduct, B]
  have small : combination (onBox B S) 1 = fun y => T (fun i => y i) := by
    funext y
    simp [combination, dotProduct, onBox, B]
  rw [full, small] at eq
  have le := (bias_restrict ψ T S univ).trans_eq eq
  rw [bias_eq_rpow_analyticRank ψ T hψ,
    bias_eq_rpow_analyticRank (V := fun i => S i) ψ (fun y => T (fun i => y i)) hψ,
    Complex.real_le_real, Real.rpow_le_rpow_left_iff
      (by exact_mod_cast Fintype.one_lt_card (α := F)), neg_le_neg_iff] at le
  exact le

end SliceCore.Rect.Phase

namespace SliceCore.Block.Rectangular
open Classical Rect.Phase

variable {I F E J : Type} {V : I → Type} [Field F] [Field E] [Fintype I]
  [∀ i, Fintype (V i)] [Nontrivial I]

/-- Zero extension does not change the minimum over any prescribed family.
No projection onto an empty side is needed. -/
theorem rank_onBox {R : Set (Pattern I)} (hr : R.Nonempty) (U : (∀ i, V i) → E)
    (S : ∀ i, Finset (V i)) :
    rank (X := fun i => S i) hr (fun y => U (fun i => y i)) = rank hr (Rect.keep S U) := by
  apply le_antisymm
  · obtain ⟨p, ok, rep⟩ := ranked hr (Rect.keep S U)
    apply rank_le hr
    refine ⟨p, ok, ?_⟩
    simpa [Rect.keep] using rep.pull (Y := fun i => S i) (fun _ a => a.val)
  · by_cases live : Nonempty (∀ i, S i)
    · obtain ⟨y₀⟩ := live
      let back (i : I) (x : V i) : S i := if hx : x ∈ S i then ⟨x,hx⟩ else y₀ i
      obtain ⟨p, ok, rep⟩ := ranked (X := fun i => S i) hr (fun y => U (fun i => y i))
      refine rank_le hr ⟨p, ok, ?_⟩
      have eq : Rect.keep S (fun x => U (fun i => (back i (x i)).val)) = Rect.keep S U := by
        funext x
        by_cases hx : ∀ i, x i ∈ S i <;> simp [Rect.keep, hx, back]
      rw [← eq]
      exact (rep.pull back).masked S
    · have zero : rank hr (Rect.keep S U) ≤ 0 := by
        refine rank_le hr ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0,
          fun j => j.elim0, fun x => ?_⟩
        have miss : ¬∀ i, x i ∈ S i := fun h => live ⟨fun i => ⟨x i,h i⟩⟩
        simp [Rect.keep, miss]
      exact zero.trans (Nat.zero_le _)

namespace Slack
variable [Fintype J] {T : J → (∀ i, V i) → F} {q e : ℕ} {A : Box F V}

/-- The smaller alphabet, not the ambient zero extension, carries the same
truncated partition rank. The box precedes the field and coefficient choices. -/
theorem Preserves.partition_cut (h : Preserves T q e A) (g : F →+* E) (a : J → E) :
    let U := fun x => ∑ j, a j * g (T j x)
    min q (rank (X := fun i => A.letters i) MonomialCover.available
      (fun y => U (fun i => y i))) = min q (rank MonomialCover.available U) := by
  intro U
  rw [rank_onBox]
  exact (h E g a _ MonomialCover.available).1

variable [Fintype E]

/-- The lower bound uses the external comparison only on the small box.
The right inequality and the whole-space easy direction are internal. -/
theorem Preserves.analytic_bounds (h : Preserves T q e A) (g : F →+* E) (a : J → E)
    {C : ℝ} (hc : 0 < C) :
    let U := fun x => ∑ j, a j * g (T j x)
    let W := fun y : ∀ i, A.letters i => U (fun i => y i)
    (rank MonomialCover.available W : ℝ) ≤ C * analyticRank W →
      min (q : ℝ) (analyticRank U) / C ≤ analyticRank W ∧ analyticRank W ≤ analyticRank U := by
  intro U W small
  have le : min q (rank MonomialCover.available U) ≤ rank MonomialCover.available W := by
    rw [← h.partition_cut g a]
    exact min_le_right _ _
  refine ⟨(div_le_iff₀ hc).mpr ?_, analyticRank_onBox_le U A.letters⟩
  rw [mul_comm]
  exact (min_le_min_left (q : ℝ) (analyticRank_le_partitionRank U)).trans
    (le_trans (by exact_mod_cast le) small)

/-- At `ceil(C*t)` either rank test decides the promised gap. The two
partition tests use the comparison on the original tensor only. -/
theorem Preserves.gap_decision (h : Preserves T q e A) (g : F →+* E) (a : J → E)
    {C t : ℝ} (hc : 0 < C) (hq : q = ⌈C*t⌉₊) :
    let U := fun x => ∑ j, a j * g (T j x)
    let W := fun y : ∀ i, A.letters i => U (fun i => y i)
    (analyticRank U < t → analyticRank W < t) ∧
    ((rank MonomialCover.available W : ℝ) ≤ C * analyticRank W →
      C*t ≤ analyticRank U → t ≤ analyticRank W) ∧
    ((rank MonomialCover.available U : ℝ) ≤ C * analyticRank U →
      analyticRank U < t → rank MonomialCover.available W < q) ∧
    (C*t ≤ analyticRank U → q ≤ rank MonomialCover.available W) ∧
    ((rank MonomialCover.available U : ℝ) < C * analyticRank U →
      analyticRank U ≤ t → rank MonomialCover.available W < q) := by
  intro U W
  have he : min q (rank MonomialCover.available W) = min q (rank MonomialCover.available U) :=
    h.partition_cut g a
  have cq : C*t ≤ q := by rw [hq]; exact Nat.le_ceil _
  have reject (lt : (rank MonomialCover.available U : ℝ) < C*t) :
      rank MonomialCover.available W < q := by
    have : rank MonomialCover.available U < q := by exact_mod_cast lt.trans_le cq
    omega
  refine ⟨fun low => lt_of_le_of_lt (analyticRank_onBox_le U A.letters) low, ?_,
    fun full low => reject (full.trans_lt (mul_lt_mul_of_pos_left low hc)), ?_,
    fun full low => reject (full.trans_le (mul_le_mul_of_nonneg_left low hc.le))⟩
  · intro small high
    apply le_trans _ ((h.analytic_bounds g a hc) small).1
    rw [le_div_iff₀ hc, mul_comm]
    exact le_min cq high
  · intro high
    have : q ≤ rank MonomialCover.available U := by
      rw [hq, Nat.ceil_le]
      exact high.trans (analyticRank_le_partitionRank U)
    omega

/-- For the opposite endpoint convention use `floor(C*t)+1`. -/
theorem Preserves.strict_gap_decision (h : Preserves T q e A) (g : F →+* E) (a : J → E)
    {C t : ℝ} (hc : 0 < C) (ht : 0 < t) (hq : q = ⌊C*t⌋₊ + 1) :
    let U := fun x => ∑ j, a j * g (T j x)
    let W := fun y : ∀ i, A.letters i => U (fun i => y i)
    ((rank MonomialCover.available U : ℝ) ≤ C * analyticRank U →
      analyticRank U ≤ t → rank MonomialCover.available W < q) ∧
    (C*t < analyticRank U → q ≤ rank MonomialCover.available W) := by
  intro U W
  have he : min q (rank MonomialCover.available W) = min q (rank MonomialCover.available U) :=
    h.partition_cut g a
  constructor
  · intro full low
    have lt := (full.trans (mul_le_mul_of_nonneg_left low hc.le)).trans_lt (Nat.lt_floor_add_one (C*t))
    have : rank MonomialCover.available U < ⌊C*t⌋₊ + 1 := by exact_mod_cast lt
    omega
  · intro high
    have lt := (Nat.floor_le (mul_pos hc ht).le).trans_lt (high.trans_le (analyticRank_le_partitionRank U))
    have : ⌊C*t⌋₊ < rank MonomialCover.available U := by exact_mod_cast lt
    omega

end Slack
end SliceCore.Block.Rectangular
