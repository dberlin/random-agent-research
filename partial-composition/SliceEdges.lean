module
public import SliceGap
@[expose] public section
namespace PartialComposition.Unbounded.SliceEdge
open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ}

def majority (z : Cube (Fin n)) (b : Bool) : Finset (Fin n) := univ.filter fun i => z i = b

def layer (n : ℕ) (b : Bool) : Finset (Cube (Fin n)) := univ.filter fun z => ∑ i, sgn (z i) = sgn b

def flip (z : Cube (Fin n)) (i : Fin n) : Cube (Fin n) := fun j => if j = i then !(z j) else z j

theorem legal {z : Cube (Fin n)} {b : Bool} (hz : z ∈ layer n b) : slice n z = some b := by
  have e := (mem_filter.mp hz).2
  rw [slice, e]
  cases b <;> norm_num [sgn]

theorem count (hm : 1 ≤ m) {z : Cube (Fin (2*m-1))} {b : Bool}
    (hz : z ∈ layer (2*m-1) b) : (majority z b).card = m := by
  have h (a : Bool) : sgn b * sgn a = 2 * (if a = b then 1 else 0) - 1 := by
    cases a <;> cases b <;> norm_num [sgn]
  have e := congrArg (sgn b * ·) (mem_filter.mp hz).2
  rw [mul_sum] at e
  simp only [h, ite_true, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at e
  rw [Nat.cast_sub (by omega : 1 ≤ 2*m)] at e
  push_cast at e
  unfold majority
  exact_mod_cast (show ((univ.filter fun i => z i = b).card : ℝ) = m by linarith)

private theorem reverse {z : Cube (Fin n)} {i : Fin n} {b : Bool}
    (hz : z ∈ layer n b) (hi : i ∈ majority z b) :
    flip z i ∈ layer n (!b) ∧ i ∈ majority (flip z i) (!b) := by
  have a := (mem_filter.mp hi).2
  have e := (mem_filter.mp hz).2
  have f : (∑ j, sgn (flip z i j)) = ∑ j, (sgn (z j) - if j = i then 2 * sgn b else 0) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; cases b <;> norm_num [flip, a, sgn]
    · simp [flip, h]
  rw [sum_sub_distrib, e] at f
  refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, by simp [flip, a]⟩⟩
  rw [f]; cases b <;> norm_num [sgn]

/-- Sum any score preserved by reversing one central edge from either endpoint. -/
theorem balance (K : Cube (Fin n) → Fin n → ℝ) (same : ∀ z i, K z i = K (flip z i) i) :
    (∑ z ∈ layer n true, ∑ i ∈ majority z true, K z i) =
      ∑ z ∈ layer n false, ∑ i ∈ majority z false, K z i := by
  rw [sum_sigma', sum_sigma']
  let turn : (Σ _ : Cube (Fin n), Fin n) → (Σ _ : Cube (Fin n), Fin n) :=
    fun e => ⟨flip e.1 e.2, e.2⟩
  have twice (e) : turn (turn e) = e := by
    obtain ⟨z,i⟩ := e
    have h : flip (flip z i) i = z := by funext j; by_cases a : j = i <;> simp [flip, a]
    simp [turn, h]
  refine sum_nbij' turn turn ?_ ?_ (fun e _ => twice e) (fun e _ => twice e) (fun e _ => same _ _)
  · intro e he; exact mem_sigma.mpr (reverse (mem_sigma.mp he).1 (mem_sigma.mp he).2)
  · intro e he; exact mem_sigma.mpr (reverse (mem_sigma.mp he).1 (mem_sigma.mp he).2)

theorem layer_size (hm : 1 ≤ m) : 0 < ((layer (2*m-1) true).card : ℝ) ∧
    ((layer (2*m-1) true).card : ℝ) = (layer (2*m-1) false).card := by
  obtain ⟨z,h⟩ := slice_nonconstant hm true
  have hz : z ∈ layer (2*m-1) true := mem_filter.mpr ⟨mem_univ _, slice_sum h⟩
  refine ⟨by exact_mod_cast card_pos.mpr ⟨z,hz⟩, ?_⟩
  have s (b : Bool) : (∑ y ∈ layer (2*m-1) b, ∑ _i ∈ majority y b, (1:ℝ)) =
      (layer (2*m-1) b).card * (m:ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by rw [sum_const, nsmul_eq_mul, mul_one, count hm hy]
  have e := balance (n:=2*m-1) (fun _ _ => 1) (fun _ _ => rfl)
  rw [s, s] at e
  exact mul_right_cancel₀ (by positivity : (m:ℝ) ≠ 0) e

variable {κ : Type} [Fintype κ] (μ v : Bool → Cube κ → ℝ)

def density (z : Cube (Fin n)) (x : Fin n → Cube κ) := ∏ j, μ (z j) (x j)

def score (P : (Fin n → Cube κ) → ℝ) (z : Cube (Fin n)) (i : Fin n) :=
  ∑ x : Fin n → Cube κ, density μ z x * v (z i) (x i) * P x

private theorem separate (z : Cube (Fin n)) (i : Fin n) (f : Fin n → Cube κ → ℝ) (c : ℝ) :
    score μ v (fun x => c * ∏ j, f j (x j)) z i =
      c * (∑ a, μ (z i) a * v (z i) a * f i a) *
      ∏ j ∈ univ.erase i, ∑ a, μ (z j) a * f j a := by
  let F (j : Fin n) (a : Cube κ) := μ (z j) a * (if j = i then v (z i) a else 1) * f j a
  have k : score μ v (fun x => c * ∏ j, f j (x j)) z i = c * ∏ j, ∑ a, F j a := by
    rw [Fintype.prod_sum F, mul_sum]
    unfold score density
    refine sum_congr rfl fun x _ => ?_
    simp only [F, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]; ring
  rw [k, ← mul_prod_erase _ (fun j => ∑ a, F j a) (mem_univ i), ← mul_assoc]
  congr 1
  · simp [F]
  · exact prod_congr rfl fun j hj => by simp [F,(mem_erase.mp hj).1]

theorem score_one (mass : ∀ b, ∑ a, μ b a = 1) (mean : ∀ b, ∑ a, μ b a * v b a = 1)
    (z : Cube (Fin n)) (i : Fin n) : score μ v (fun _ => 1) z i = 1 := by
  simpa [mass,mean] using separate μ v z i (fun _ _ => 1) 1

/-- Orthogonality in the changed block equates the two signed endpoint scores. -/
theorem score_flip {D : ℕ} {P : (Fin n → Cube κ) → ℝ}
    (orth : ∀ p, Deg (ordinary κ).coord D p →
      ∑ x, μ true x * v true x * p x = ∑ x, μ false x * v false x * p x)
    (hp : Deg (blocks fun _ : Fin n => κ).coord D P) (z : Cube (Fin n)) (i : Fin n) :
    score μ v P z i = score μ v P (flip z i) i := by
  apply Secret.factor _ (joint_deg hp) (fun Q => score μ v Q z i = score μ v Q (flip z i) i)
  · intro u w hu hw; unfold score at *; simp only [mul_add, sum_add_distrib, hu, hw]
  intro c d f hd hf
  rw [separate, separate]
  have e := orth (f i) ((hf i).mono ((single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ i)).trans hd))
  congr 1
  · cases h : z i <;> simp [flip,h,e]
  · exact prod_congr rfl fun j hj => by simp [flip,(mem_erase.mp hj).1]

#check balance
#check score_flip
#print axioms balance
#print axioms score_flip
end
end PartialComposition.Unbounded.SliceEdge
