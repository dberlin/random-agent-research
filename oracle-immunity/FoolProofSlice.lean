module
public import FoolProofWalsh

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset
variable {n q t k : ℕ}

def part (c : Fin n → Fin q) (j : Fin q) (s : SetN n) := s.filter (fun i => c i = j)

theorem chi_slice (j : Fin q) (r : Mask n q) (x : Cube n) (s : SetN n) :
    χ s (slice j r x) = χ (s.filter (fun i => r.1 i ≠ j)) r.2 * χ (part r.1 j s) x := by
  unfold χ part
  rw [← prod_filter_mul_prod_filter_not s (fun i => r.1 i = j),mul_comm]
  congr 1
  · exact prod_congr rfl (fun i hi => by simp [slice,(mem_filter.mp hi).2])
  · exact prod_congr rfl (fun i hi => by simp [slice,(mem_filter.mp hi).2])

theorem coeff_slice (j : Fin q) (r : Mask n q) (a : SetN n → ℚ) (z : SetN n) :
    coeff (fun x => synth a (slice j r x)) z = ∑ s, a s *
      χ (s.filter (fun i => r.1 i ≠ j)) r.2 * (if part r.1 j s = z then 1 else 0) := by
  unfold synth coeff
  simp only [sum_mul,chi_slice,mul_assoc]
  rw [avg_sum _ (fun s x => a s * (χ (s.filter (fun i => r.1 i ≠ j)) r.2 *
    (χ (part r.1 j s) x * χ z x)))]
  simp_rw [avg_mul]
  exact sum_congr rfl (fun s _ => by rw [← chi_coeff]; rfl)

theorem avg_slice (j : Fin q) (c : Fin n → Fin q) (f : Fn n) :
    avg (fun y => avg (fun x => f (slice j (c,y) x))) = avg f := by
  let swap := fun p : Cube n × Cube n => (slice j (c,p.1) p.2,slice j (c,p.2) p.1)
  have hinv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> simp only [swap,slice] <;> split <;> rfl
  have he : avg (fun p => f (swap p).1) = avg (fun p : Cube n × Cube n => f p.1) := by
    unfold avg
    exact congrArg (fun a : ℚ => a / Fintype.card (Cube n × Cube n))
      (Equiv.sum_comp (show Equiv.Perm (Cube n × Cube n) from ⟨swap,swap,hinv,hinv⟩) (fun p => f p.1))
  rw [avg_prod,avg_prod] at he
  simpa only [avg_const] using he

theorem sliced_tail (f : Fn n) (c : Fin n → Fin q) (j : Fin q) (k : ℕ) :
    avg (fun y => tail k (fun x => f (slice j (c,y) x))) =
      ∑ s : SetN n, if k < (part c j s).card then coeff f s ^ 2 else 0 := by
  let a := fun s => if k < (part c j s).card then coeff f s else 0
  have he (y : Cube n) : tail k (fun x => f (slice j (c,y) x)) =
      avg (fun x => (synth a (slice j (c,y) x)) ^ 2) := by
    rw [parseval (fun x => synth a (slice j (c,y) x))]
    apply sum_congr rfl
    intro z _
    have h : coeff (fun x => synth a (slice j (c,y) x)) z =
        if k < z.card then coeff (fun x => f (slice j (c,y) x)) z else 0 := by
      have hf : (fun x => f (slice j (c,y) x)) = fun x => synth (coeff f) (slice j (c,y) x) :=
        funext (fun x => (inversion _ _).symm)
      rw [hf,coeff_slice,coeff_slice]
      by_cases hz : k < z.card
      · rw [ite_eq_left hz]
        apply sum_congr rfl
        intro s _
        by_cases h : part c j s = z <;> simp [a,h,hz]
      rw [ite_eq_right hz]
      apply sum_eq_zero
      intro s _
      by_cases h : part c j s = z <;> simp [a,h,hz]
    rw [h]; split <;> simp
  simp_rw [he]
  rw [avg_slice j c (fun x => synth a x ^ 2),parseval]
  apply sum_congr rfl
  intro s _
  rw [synth_coeff]
  unfold a; split <;> simp

theorem partition_tail [NeZero q] (f : Fn n) (k : ℕ) :
    tail (q*k) f ≤ ∑ j : Fin q, avg (fun r : Mask n q => tail k (fun x => f (slice j r x))) := by
  simp_rw [avg_prod,sliced_tail]
  rw [← avg_sum _ (fun j (c : Fin n → Fin q) => ∑ s : SetN n,
    if k < (part c j s).card then coeff f s ^ 2 else 0)]
  refine le_trans (avg_const (α := Fin n → Fin q) (tail (q*k) f)).symm.le (avg_mono ?_)
  intro c
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  have hnn (j : Fin q) (_ : j ∈ univ) :
      (0 : ℚ) ≤ if k < (part c j s).card then coeff f s ^ 2 else 0 := by
    split; exact sq_nonneg _; exact le_rfl
  split
  · next h =>
    have hex : ∃ j, k < (part c j s).card := by
      by_contra! hn
      have hsum := sum_le_card_nsmul univ (fun j => (part c j s).card) k (fun j _ => hn j)
      simp only [part,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,card_univ,
        Fintype.card_fin,smul_eq_mul] at hsum
      omega
    obtain ⟨j,hj⟩ := hex
    exact le_trans (ite_eq_left hj).symm.le (single_le_sum hnn (mem_univ j))
  · exact sum_nonneg hnn

#print axioms partition_tail
end Oracle.PH.Fool
