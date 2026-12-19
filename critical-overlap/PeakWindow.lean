module
public import Separated

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Finset Real
open scoped Classical

variable {α : Type} [Fintype α] (p : Walk α)

def apart (n D : ℕ) (h : ℝ) (x : Fin n → α) : Prop :=
  ∃ i j : Time n, i.val + D ≤ j.val ∧ p.peakGap n i x ≤ h ∧ p.peakGap n j x ≤ h

def edge (n R : ℕ) (h : ℝ) (x : Fin n → α) : Prop :=
  ∃ j : Time n, n < j.val + R ∧ p.peakGap n j x ≤ h

private lemma survive_nn (d : ℕ) (h : ℝ) : 0 ≤ p.survive d h := by
  rw [← p.avg_const d 0]
  exact p.avg_mono fun x => by unfold alive; split <;> norm_num

private lemma survive_sum (n : ℕ) {A h : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (hu : ∀ j : ℕ, p.survive j h * √(j+1:ℝ) ≤ A*(1+h)) :
    ∑ i : Time n, p.survive i.val h ≤ A*(1+h)*(2*√(n+1:ℝ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => p.survive j h) (n+1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (inverse_root_sum n) (by positivity : 0 ≤ A*(1+h)))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hu j

/-- Union only over the earlier visit: restarting at the first later return
saves a factor of the horizon compared with counting all pairs of times. -/
theorem apart_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n D R : ℕ) (h : ℝ), 0 ≤ h →
    p.avg n (fun x => if p.apart n D h x then 1 else 0) ≤
      p.avg n (fun x => if p.edge n R h x then 1 else 0) +
      C * ((1+h)^2 * (1+2*h) * √(n+1:ℝ) / (√(D+1:ℝ) * √(R+1:ℝ))) := by
  obtain ⟨A,hA,ha⟩ := p.reversedSign.half_line_succ
  obtain ⟨B,hB,hb⟩ := p.half_line_succ
  refine ⟨2*A*B^2,by positivity,fun n D R h hh => ?_⟩
  let visit := fun (i : Time n) (x : Fin n → α) => if p.peakGap n i x ≤ h ∧ ∃ j : Time n,
    i.val + D ≤ j.val ∧ j.val + R ≤ n ∧ p.peakGap n j x ≤ h then (1:ℝ) else 0
  have hv (i x) : 0 ≤ visit i x := by unfold visit; split <;> norm_num
  have bound (x : Fin n → α) : (if p.apart n D h x then (1:ℝ) else 0) ≤
      (if p.edge n R h x then 1 else 0) + ∑ i, visit i x := by
    have hz := sum_nonneg (s := univ) fun i _ => hv i x
    split_ifs with hp he <;> try linarith only [hz]
    obtain ⟨i,j,hij,hi,hj⟩ := hp
    have hR : j.val + R ≤ n := le_of_not_gt fun hjr => he ⟨j,hjr,hj⟩
    rw [zero_add]
    apply le_trans _ (single_le_sum (f := fun t => visit t x) (fun k _ => hv k x) (mem_univ i))
    exact le_of_eq (ite_eq_left ⟨hi,j,hij,hR,hj⟩).symm
  apply (p.avg_mono bound).trans
  have swap : p.avg n (fun x => (if p.edge n R h x then (1:ℝ) else 0) + ∑ i, visit i x) =
      p.avg n (fun x => if p.edge n R h x then 1 else 0) + ∑ i, p.avg n (visit i) := by
    simp only [avg, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm (s := univ) (t := (univ : Finset (Time n)))]
  rw [swap]
  apply add_le_add le_rfl
  refine (sum_le_sum (s := univ) fun i _ => p.separated_bound n i D R h).trans ?_
  rw [← sum_mul, ← sum_mul]
  have hd := (le_div_iff₀ (by positivity : 0 < √(D+1:ℝ))).mpr (hb D h hh)
  have hr := (le_div_iff₀ (by positivity : 0 < √(R+1:ℝ))).mpr (hb R (2*h) (by positivity))
  have hs := p.reversedSign.survive_sum n hA hh (fun j => ha j h hh)
  apply (mul_le_mul (mul_le_mul hs hd (p.survive_nn _ _) (by positivity)) hr
    (p.survive_nn _ _) (by positivity)).trans_eq
  ring

end
end CriticalOverlap.Walk
