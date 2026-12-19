module
public import Walk

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Finset Real
open scoped Classical
variable {α : Type} [Fintype α] (p : Walk α)

def visits (n : ℕ) (h : ℝ) (x : Fin n → α) :=
  ∑ t : Time n, exp (-(h + ∑ i : Fin n with i.val < t.val, p.z (x i)))

def reward (n : ℕ) (h : ℝ) := p.avg n (fun x => p.alive n h x * p.visits n h x)

private lemma visits_cons (n : ℕ) (h : ℝ) (a : α) (x : Fin n → α) :
    p.visits (n+1) h (Fin.cons a x) = exp (-h) + p.visits n (h+p.z a) x := by
  unfold visits Time; rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.not_lt_zero,filter_false,sum_empty,add_zero]
  congr 1; refine sum_congr rfl fun t _ => ?_
  rw [sum_filter,Fin.sum_univ_succ,sum_filter]; simp [add_assoc]

private lemma reward_step (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    p.reward (n+1) h = exp (-h) * p.survive (n+1) h +
      p.mean (fun a => p.reward n (h+p.z a)) := by
  rw [reward, survive, avg_succ, avg_succ]
  simp only [visits_cons,alive_cons _ _ hh,mul_add,avg_add,reward,mean,
    mul_comm (p.alive _ _ _) (exp (-h)), avg_mul]
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma dead {n : ℕ} {h : ℝ} (hh : h < 0) : p.reward n h = 0 := by
  have hd (x : Fin n → α) : ¬p.above n h x := fun he => by
    have h0 := he 0; simp at h0; exact hh.not_ge h0
  simp [reward,alive,hd]

private lemma exp_strict : 1 < p.mean (fun a => exp (-(p.z a)/2)) := by
  have he : ∃ a, 0 < p.w a * p.z a ^ 2 := by
    by_contra! hn; exact p.spread.not_ge (sum_nonpos fun a _ => hn a)
  obtain ⟨a,ha⟩ := he
  have hz : p.z a ≠ 0 := by intro h; simp [h] at ha
  have hw : 0 < p.w a := lt_of_le_of_ne (p.nonneg a) (by intro h; rw [← h,zero_mul] at ha; linarith)
  calc
    1 = ∑ i, p.w i * (-(p.z i)/2 + 1) := by
      have hi (i : α) : p.w i * (-(p.z i)/2 + 1) = (-1/2) * (p.w i * p.z i) + p.w i := by ring
      simp only [hi, sum_add_distrib,← mul_sum,p.centered,p.norm,mul_zero,zero_add]
    _ < _ := by
      refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (p.nonneg i)) ?_
      exact ⟨a,mem_univ _,mul_lt_mul_of_pos_left (add_one_lt_exp (by simpa using hz)) hw⟩

/-- A nonnegative potential on the half-line paying for one visit at the current height. -/
private lemma potential : ∃ (A : ℝ) (V : ℝ → ℝ), 1 ≤ A ∧ (∀ h, 0 ≤ V h) ∧
    (∀ h, V h ≤ A) ∧ (∀ h : ℝ, 0 ≤ h → 1 ≤ V h) ∧
    ∀ h : ℝ, 0 ≤ h → exp (-h/2) + p.mean (fun a => V (h + p.z a)) ≤ V h := by
  let K := ∑ a, |p.z a|
  have hK : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  let M := p.mean (fun a => exp (-(p.z a)/2))
  let B := (M-1)⁻¹
  have hm : 1 < M := p.exp_strict
  have hb : 0 < B := inv_pos.mpr (by linarith)
  let A := 1+B*exp (K/2)
  let V := fun h : ℝ => if h < 0 then (0:ℝ) else A - B*exp (-h/2)
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hv (h : ℝ) (hs : -K ≤ h) : 1 ≤ A - B * exp (-h/2) := by
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -h/2 ≤ K/2 by linarith)) hb.le
    unfold A; linarith
  refine ⟨A,V,ha,?_,?_,?_,?_⟩
  · intro h; unfold V; split
    · exact le_rfl
    · exact zero_le_one.trans (hv h (by linarith))
  · intro h; unfold V; split
    · linarith
    · exact sub_le_self _ (by positivity)
  · intro h hh; unfold V; rw [ite_eq_right (not_lt.mpr hh)]; exact hv _ (by linarith)
  intro h hh
  have he (a : α) : V (h+p.z a) ≤ A - B*exp (-h/2)*exp (-p.z a/2) := by
    rw [mul_assoc,← exp_add,show -h/2 + -p.z a/2 = -(h+p.z a)/2 by ring]
    unfold V; split
    · have hka : |p.z a| ≤ K := single_le_sum (fun i _ => abs_nonneg (p.z i)) (mem_univ a)
      exact zero_le_one.trans (hv _ (by linarith [(abs_le.mp hka).1]))
    · exact le_rfl
  have hsum : p.mean (fun a => V (h+p.z a)) ≤ A - B*exp (-h/2)*M := by
    have hf := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (he i) (p.nonneg i)
    simp only [mul_sub,sum_sub_distrib,← sum_mul,p.norm,one_mul] at hf
    apply hf.trans_eq
    unfold M mean; rw [mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
  have hi : B*(M-1) = 1 := inv_mul_cancel₀ (by linarith)
  change _ ≤ (if h < 0 then (0:ℝ) else A - B*exp (-h/2))
  rw [ite_eq_right (not_lt.mpr hh)]
  linarith only [hsum,congrArg (fun z => z * exp (-h/2)) hi]

private lemma survive_le (n : ℕ) (h : ℝ) : p.survive n h ≤ 1 := by
  rw [← p.avg_const n 1]; apply avg_mono; intro x; unfold alive; split <;> norm_num

private lemma walk_rec (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    p.survive (n+1) h = p.mean (fun a => p.survive n (h+p.z a)) := by
  simp only [survive,avg_succ,alive_cons _ _ hh]

/-- First pay for all late visits using survival to the cut. Earlier visits
carry the additional cost of surviving at least `m` further steps. -/
theorem reward_bound {C : ℝ} (hc : 0 < C)
    (hu : ∀ (n : ℕ) (h : ℝ), 0 ≤ h → p.survive n h * √(n:ℝ) ≤ C*(1+h)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, p.reward n 0 * √(n:ℝ) ≤ D := by
  obtain ⟨A,V,ha,hv,hA,hv1,hstep⟩ := p.potential
  have hmono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : p.mean f ≤ p.mean g :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)
  have base (n : ℕ) (h : ℝ) : p.reward n h ≤ V h := by
    induction n generalizing h with
    | zero =>
      rcases lt_or_ge h 0 with hh | hh
      · rw [p.dead hh]; exact hv _
      · have h0 : ∀ x : Fin 0 → α, p.above 0 h x := by simp [above, hh]
        have he : p.reward 0 h = exp (-h) := by simp [reward,avg,alive,visits,Time,h0]
        rw [he]; exact (exp_le_one_iff.mpr (by linarith)).trans (hv1 h hh)
    | succ n ih =>
      rcases lt_or_ge h 0 with hh | hh
      · rw [p.dead hh]; exact hv _
      rw [reward_step _ _ hh]
      apply le_trans _ (hstep h hh)
      exact add_le_add ((mul_le_of_le_one_right (exp_pos _).le (p.survive_le _ _)).trans
        (exp_le_exp.mpr (by linarith))) (hmono fun a => ih _)
  have split_bound (m j : ℕ) (h : ℝ) : p.reward (m+j) h * √(m:ℝ) ≤
      2*C*V h + (A*√(m:ℝ))*p.survive j h := by
    induction j generalizing h with
    | zero =>
      rcases lt_or_ge h 0 with hh | hh
      · rw [p.dead hh]; have hn : 0 ≤ p.survive 0 h := by
          unfold survive avg; refine sum_nonneg fun x _ => mul_nonneg
            (prod_nonneg fun i _ => p.nonneg _) (by unfold alive; split <;> norm_num)
        have ha0 : 0 ≤ A := by linarith
        exact le_trans (by simp : (0:ℝ)*√(m:ℝ) ≤ 0) (add_nonneg
          (mul_nonneg (by positivity) (hv _)) (mul_nonneg (by positivity) hn))
      · have he : p.survive 0 h = 1 := by simp [survive,avg,alive,above,hh]
        rw [he,mul_one,Nat.add_zero]
        exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hv _))
          (mul_le_mul_of_nonneg_right ((base _ _).trans (hA _)) (by positivity))
    | succ j ih =>
      rcases lt_or_ge h 0 with hh | hh
      · have hd (x : Fin (j+1) → α) : ¬p.above (j+1) h x := fun he => by
          have h0 := he 0; simp at h0; exact hh.not_ge h0
        rw [p.dead hh]; simp only [survive,avg,alive,ite_eq_right (hd _),mul_zero,sum_const_zero,
          zero_mul,add_zero]; exact mul_nonneg (by positivity) (hv _)
      rw [Nat.add_succ,reward_step _ _ hh,walk_rec _ j hh,add_mul]
      have hsum := hmono (fun a => ih (h+p.z a))
      have hm (f : α → ℝ) (d : ℝ) : p.mean (fun a => d * f a) = d*p.mean f := by
        unfold mean; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have hm' (f : α → ℝ) (d : ℝ) : p.mean (fun a => f a * d) = p.mean f*d := by
        simp only [mean,mul_assoc,sum_mul]
      have hadd (f g : α → ℝ) : p.mean (fun a => f a + g a) = p.mean f + p.mean g := by
        simp only [mean,mul_add,sum_add_distrib]
      rw [hm',hadd,hm,hm] at hsum
      have hs : p.survive (m+j+1) h * √(m:ℝ) ≤ C*(1+h) := by
        have hn : 0 ≤ p.survive (m+j+1) h := by
          unfold survive avg; refine sum_nonneg fun x _ => mul_nonneg
            (prod_nonneg fun i _ => p.nonneg _) (by unfold alive; split <;> norm_num)
        exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr
          (show m ≤ m+j+1 by omega))) hn).trans (hu _ _ hh)
      have he : exp (-h) * (1+h) ≤ 2 * exp (-h/2) := by
        rw [show -h/2 = -h+h/2 by ring,exp_add]
        nlinarith only [mul_le_mul_of_nonneg_left (show 1+h ≤ 2*exp (h/2) by
          linarith [add_one_le_exp (h/2)]) (exp_pos (-h)).le]
      linarith only [hsum, mul_le_mul_of_nonneg_left hs (exp_pos (-h)).le,
        mul_le_mul_of_nonneg_left he hc.le,mul_le_mul_of_nonneg_left (hstep h hh) hc.le]
  have hal : 0 < A := by linarith
  refine ⟨8*(C+1)*A, by positivity, fun n => ?_⟩
  let m := n - n/2
  let j := n/2
  have he : m+j=n := by unfold m j; omega
  have hm : √(n:ℝ) ≤ 2*√(m:ℝ) := by
    have h1 : (n:ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by unfold m; omega)
    nlinarith [sq_sqrt (Nat.cast_nonneg n),sq_sqrt (Nat.cast_nonneg m),sqrt_nonneg (m:ℝ)]
  by_cases hn : n < 2
  · have hs : √(n:ℝ) ≤ 1 := by simpa using Real.sqrt_le_sqrt (show (n:ℝ) ≤ 1 by exact_mod_cast (show n ≤ 1 by omega))
    nlinarith only [mul_le_mul_of_nonneg_right ((base n 0).trans (hA 0)) (sqrt_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_left hs hal.le, hal, mul_pos hc hal]
  have hmj : √(m:ℝ) ≤ 2*√(j:ℝ) := by
    have h1 : (m:ℝ) ≤ 2*j := by exact_mod_cast (show m ≤ 2*j by unfold m j; omega)
    nlinarith [sq_sqrt (Nat.cast_nonneg m),sq_sqrt (Nat.cast_nonneg j),sqrt_nonneg (j:ℝ)]
  have hz : 0 ≤ p.survive j 0 := by
    unfold survive avg; refine sum_nonneg fun x _ => mul_nonneg
      (prod_nonneg fun i _ => p.nonneg _) (by unfold alive; split <;> norm_num)
  have hbound := split_bound m j 0
  rw [he] at hbound
  have hz' : √(m:ℝ) * p.survive j 0 ≤ 2*C := by
    nlinarith only [mul_le_mul_of_nonneg_right hmj hz, hu j 0 le_rfl]
  rcases le_total (p.reward n 0) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (sqrt_nonneg _)).trans (by positivity)
  nlinarith only [hal,mul_le_mul_of_nonneg_left hm hpos, hbound,
    mul_le_mul_of_nonneg_left (hA 0) hc.le,mul_le_mul_of_nonneg_left hz' hal.le]

end
end CriticalOverlap.Walk
