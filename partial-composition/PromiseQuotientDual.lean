module

public import PromiseQuotientWitness

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {w : I → ℕ} {f : Promise (Cube I)} {d : ℕ}

def spaceBelow (w : I → ℕ) (d : ℕ) : Submodule ℝ (Cube I → ℝ) where
  carrier := {p | Budget w bit d p}
  zero_mem' := Budget.constant 0
  add_mem' := fun a b => Budget.add a b
  smul_mem' := fun c _ h => Budget.smul c h

omit [Fintype I] in
lemma character_price (w : I → ℕ) (S : Finset I) : Budget w bit (∑ i ∈ S, w i) (walsh S) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Budget.const 1
  | @insert i S hi ih =>
    rw [sum_insert hi]
    convert (Budget.var i).mul ih using 1
    funext x
    rw [walsh,prod_insert hi,walsh]

omit [Fintype I] in
lemma half_cost (total : ∀ z, ∃ b, f z = some b) {p : Cube I → ℝ}
    (h : Budget w bit d p) (close : ∀ z, |p z-label f z| ≤ 1/2) : price w f ≤ d := by
  apply Nat.sInf_le (s:=costs w f)
  refine ⟨_,h.smul (2/3),?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := total z
    have l := abs_le.mp (close z)
    rw [label,hb,Option.elim_some] at l
    rw [abs_le]
    cases b <;> norm_num [sgn] at l <;> constructor <;> linarith
  intro z b hb
  have l := abs_le.mp (close z)
  rw [label,hb,Option.elim_some] at l
  cases b <;> norm_num [sgn] at l ⊢ <;> linarith

lemma dual_raw (total : ∀ z, ∃ b, f z = some b) (low : d < price w f) :
    ∃ φ : Cube I → ℝ, (∀ p, Budget w bit d p → ∑ z, φ z*p z = 0) ∧
      (1/2)*(∑ z, |φ z|) < ∑ z, φ z*label f z := by
  let U := spaceBelow w d
  let s := Set.pi Set.univ (fun z => Set.Icc (label f z-1/2) (label f z+1/2))
  have sc : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have sv : Convex ℝ s := convex_pi fun _ _ => convex_Icc _ _
  have dis : Disjoint s (U : Set (Cube I → ℝ)) := by
    rw [Set.disjoint_left]
    intro p hp hu
    apply low.not_ge
    apply half_cost total (show Budget w bit d p from hu)
    intro z
    have l := hp z (Set.mem_univ _)
    rw [abs_le]
    exact ⟨by linarith only [l.1],by linarith only [l.2]⟩
  obtain ⟨L,u,v,left,gap,right⟩ := geometric_hahn_banach_compact_closed sv sc U.convex
    (Submodule.isClosed_of_finiteDimensional U) dis
  have zero (p : Cube I → ℝ) (hp : p ∈ U) : L p = 0 := by
    by_contra ne
    have b := right ((v/L p) • p) (U.smul_mem _ hp)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at b
    exact (lt_irrefl _ b)
  have top := right 0 U.zero_mem
  rw [map_zero] at top
  -- Use the same point masses as `Unbounded.expand_functional`, whose
  -- domain is abstract and has no computable equality in its statement.
  let : DecidableEq (Cube I) := fun a b => Classical.propDecidable (a = b)
  let φ := fun z : Cube I => -L (Pi.single z 1)
  have eval (a : Cube I → ℝ) : ∑ z, φ z*a z = -L a := by
    rw [Unbounded.expand_functional,← sum_neg_distrib]
    apply sum_congr rfl
    intro z _
    unfold φ
    rw [neg_mul,mul_comm]
  refine ⟨φ,fun p hp => by rw [eval,zero _ hp,neg_zero],?_⟩
  let e := fun z => if 0 ≤ L (Pi.single z 1) then (1/2:ℝ) else -1/2
  have mem : label f + e ∈ s := by
    intro z _
    simp only [Pi.add_apply,Set.mem_Icc,e]
    split <;> constructor <;> linarith
  have cost : L e = (1/2)*(∑ z, |φ z|) := by
    rw [Unbounded.expand_functional,mul_sum]
    apply sum_congr rfl
    intro z _
    unfold e φ
    split
    · rename_i h; rw [abs_neg,abs_of_nonneg h]
    · rename_i h; rw [abs_neg,abs_of_neg (not_le.mp h),neg_div,neg_mul,mul_neg]
  have sep := left _ mem
  rw [map_add,cost] at sep
  rw [eval]
  linarith

/-- Strict correlation, without a limiting argument: price is the original
bounded signed margin optimum, not an unconstrained legal-only minimum. -/
theorem total_witness (total : ∀ z, ∃ b, f z = some b) (positive : 0 < price w f) :
    ∃ φ : Cube I → ℝ, Witness f φ ∧ ∀ S, moment φ S ≠ 0 → price w f ≤ ∑ i ∈ S, w i := by
  obtain ⟨ψ,ann,big⟩ := dual_raw total (Nat.sub_lt positive (by decide : 0 < 1))
  let m := ∑ z, |ψ z|
  have pm : 0 < m := by
    by_contra! h
    have none (z) : ψ z = 0 := by
      have a : |ψ z| ≤ m := single_le_sum (f:=fun x => |ψ x|) (fun _ _ => abs_nonneg _) (mem_univ z)
      exact abs_nonpos_iff.mp (a.trans h)
    simp [none] at big
  refine ⟨fun z => ψ z/m,⟨?_,fun z _ => total z,?_⟩,?_⟩
  · simp only [abs_div,abs_of_pos pm,← sum_div]
    exact div_self pm.ne'
  · simp only [div_mul_eq_mul_div,← sum_div]
    exact (lt_div_iff₀ pm).mpr big
  intro S nz
  by_contra! h
  apply nz
  simp only [moment,div_mul_eq_mul_div,← sum_div]
  rw [ann _ ((character_price w S).mono (by omega)),zero_div]

end PartialComposition.PriceQuotient
