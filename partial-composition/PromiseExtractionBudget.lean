module

public import PromiseExtractionTariff

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

variable {I T Ω : Type} {w : I → ℕ} {x : T → Ω → ℝ} {k D : ℕ} {p : Ω → ℝ}

lemma budget_subst (d : Deg x D p) (v : Cube I → Ω)
    (h : ∀ i, Budget w bit k (fun z => x i (v z))) :
    Budget w bit (D*k) (fun z => p (v z)) := by
  induction d with
  | const c => exact Budget.constant c
  | var i => rw [one_mul]; exact h i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => rw [Nat.add_mul]; exact a.mul b
  | mono _ l a => exact a.mono (Nat.mul_le_mul_right _ l)

lemma unary (i : I) (e : w i ≤ k) (p : Bool → ℝ) : Budget w bit k (fun z => p (z i)) := by
  convert (Budget.constant ((p true+p false)/2)).add
    (((Budget.var (x:=bit) i).mono e).smul ((p true-p false)/2)) using 1
  funext z
  unfold bit
  cases z i <;> simp [sgn] <;> ring

variable [Fintype I]

def bill (D : ℕ) (S : Finset ℕ) := ∑ j ∈ S, toll (depth D j)

theorem bill_limit (S : Finset ℕ) (sub : S ⊆ stages D w) : bill D S ≤ 2/31 := by
  have m : S.image (depth D) ⊆ Finset.range (D+1) := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self ..))
  rw [bill,← sum_image ((depth_inj D w).mono sub)]
  apply (sum_le_sum_of_subset_of_nonneg m (fun j _ _ => by unfold toll; positivity)).trans
  simp only [toll,pow_succ,← mul_sum,← sum_mul]
  have a := geom_sum_mul_neg (1/32:ℝ) (D+1)
  linarith [show 0 ≤ (1/32:ℝ)^(D+1) by positivity]

abbrev Band (D : ℕ) (w : I → ℕ) (j : ℕ) := {i // bucket D (w i) = j}

def restrictSigns {j : ℕ} (z : Cube I) (i : Band D w j) := z i.val

theorem stage_budget {j : ℕ} {q : Cube (Band D w j) → ℝ} (d : Deg bit (depth D j) q) :
    Budget w bit (D*charge) (fun z => q (restrictSigns z)) := by
  by_cases e : depth D j = 0
  · rw [e] at d
    let u := univ.sup w
    have a : ∀ i : Band D w j, Budget w bit u (fun z => bit i (restrictSigns z)) :=
      fun i => (Budget.var i.val).mono (le_sup (f:=w) (mem_univ i.val))
    exact (budget_subst d restrictSigns a).mono (by simp)
  have a : ∀ i : Band D w j, Budget w bit (2^j*charge) (fun z => bit i (restrictSigns z)) :=
    fun i => (Budget.var i.val).mono (wire_cap i.property e)
  apply (budget_subst d restrictSigns a).mono
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

end PartialComposition.BinExtraction
