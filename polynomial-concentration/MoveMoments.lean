module

public import MoveCost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge
open scoped BigOperators

variable {I E F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] {W : Cube I → F}

theorem weighted_mono {f g : Cube I → ℝ} (he : ∀ x, f x ≤ g x) : weighted W f ≤ weighted W g :=
  div_le_div_of_nonneg_right (expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (he x)
    (sq_nonneg _)) (size_nonneg W)

theorem weighted_step (f g : Cube I → ℝ) (c : ℝ) :
    weighted W (fun x => f x + c*g x) = weighted W f + c * weighted W g := by
  simp only [weighted,mul_add,mul_left_comm _ c,expect_add_distrib,← mul_expect,add_div,mul_div_assoc]

/-- Stieltjes summation on the actual finite support, so the cap and the
threshold may be any nonnegative reals. -/
theorem integrate {f : Cube I → ℝ} {A : ℝ} (ha : 0 ≤ A) (hf : ∀ x, 0 ≤ f x)
    (ht : ∀ t : ℝ, 0 < t → weighted W (fun x => if t ≤ f x then 1 else 0) ≤ A / Real.sqrt t)
    {n : ℝ} (hn : 0 ≤ n) :
    weighted W (fun x => min n (f x)) ≤ 2*A*Real.sqrt n := by
  classical
  suffices ∀ S : Finset ℝ, ∀ n : ℝ, 0 ≤ n → (∀ x, 0 < f x → f x < n → f x ∈ S) →
      weighted W (fun x => min n (f x)) ≤ 2*A*Real.sqrt n from
    this (univ.image f) n hn (fun x _ _ => mem_image_of_mem _ (mem_univ x))
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro b hb hs
    by_cases hb' : b = 0
    · simp [hb', min_eq_left (hf _), weighted]
    let T := S.filter fun t => 0 < t ∧ t < b
    let a := (insert 0 T).max' (insert_nonempty ..)
    have hm : a ∈ insert 0 T := max'_mem _ _
    have ha0 : 0 ≤ a := le_max' _ _ (mem_insert_self ..)
    have hab : a < b := by
      rcases mem_insert.mp hm with he|hT
      · exact he.trans_lt (hb.lt_of_ne (Ne.symm hb'))
      exact (mem_filter.mp hT).2.2
    have step (x : Cube I) : min b (f x) ≤ min a (f x) + (b-a)*(if b ≤ f x then 1 else 0) := by
      split
      · rename_i hx
        rw [min_eq_left hx, min_eq_left (hab.le.trans hx)]; linarith
      · rename_i hx
        have hfa : f x ≤ a := by
          rcases (hf x).eq_or_lt with he|he
          · exact he.symm.trans_le ha0
          exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hs x he (not_le.mp hx), he, not_le.mp hx⟩))
        rw [min_eq_right hfa, mul_zero, add_zero]; exact min_le_right ..
    have hi : weighted W (fun x => min a (f x)) ≤ 2*A*Real.sqrt a := by
      rcases mem_insert.mp hm with he|hT
      · simp [he, min_eq_left (hf _), weighted]
      apply ih (S.erase a) (erase_ssubset (mem_filter.mp hT).1) a ha0
      intro x hx hx'
      exact mem_erase.mpr ⟨hx'.ne, hs x hx (hx'.trans hab)⟩
    refine (weighted_mono (W := W) step).trans ?_
    rw [weighted_step]
    have hb0 := hb.lt_of_ne (Ne.symm hb')
    refine (add_le_add hi (mul_le_mul_of_nonneg_left (ht b hb0) (sub_nonneg.mpr hab.le))).trans ?_
    have he : (b-a) ≤ 2 * (Real.sqrt b - Real.sqrt a) * Real.sqrt b := by
      nlinarith [Real.sq_sqrt hb,Real.sq_sqrt ha0,sq_nonneg (Real.sqrt b-Real.sqrt a)]
    rw [← mul_div_assoc, ← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he ha]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  {P : Cube I → E} {k d : ℕ} {ε : ℝ}

theorem local_cost (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W) (hε : 0 < ε) :
    weighted W (fun x => ∑ i, cost ε (P x) (P (toggle i x))) ≤
      weighted W (fun x => min (Fintype.card I : ℝ) (localSum P univ x / ε^2)) ∧
    weighted W (fun x => min (Fintype.card I : ℝ) (localSum P univ x / ε^2)) ≤
      6*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*Fintype.card I)/ε := by
  constructor
  · apply weighted_mono
    intro x
    refine le_min ?_ ?_
    · simpa [cost] using sum_le_sum (s := univ) (fun i _ => min_le_left 1 (D (P x) (P (toggle i x))/ε^2))
    · rw [localSum,sum_div]; exact sum_le_sum fun _ _ => min_le_right ..
  · have hc := C_pos
    refine le_trans (integrate (A := 3*C*(d : ℝ)^2*Real.sqrt ((k : ℝ)+1)/ε) (by positivity)
      (fun x => div_nonneg (local_nonneg P univ x) (sq_nonneg ε)) ?_ (by positivity)) ?_
    · intro t ht
      simp_rw [le_div_iff₀ (sq_pos_of_pos hε)]
      refine (relative_tail hp hd hw (by positivity : 0 < t * ε^2)).trans_eq ?_
      rw [Real.sqrt_div (by positivity),Real.sqrt_mul ht.le,Real.sqrt_sq hε.le]; ring
    · rw [Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ)+1)]; exact le_of_eq (by ring)

theorem threshold_mean {Q : Cube I → ℝ} (hq : Poly univ d Q) (hd : 1 ≤ d) (hw : Poly univ k W)
    (zero : Bool) : weighted W (sensitivity Q zero) ≤
      6*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*Fintype.card I) := by
  refine (weighted_mono (W := W) (f := sensitivity Q zero)
    (g := fun x => min (Fintype.card I : ℝ) (localSum Q univ x / 1^2)) ?_).trans ?_
  · intro x
    refine le_min ?_ (by simpa using sensitivity_le Q zero x)
    have h (i : I) : (if threshold zero (Q x) = threshold zero (Q (toggle i x)) then (0 : ℝ) else 1) ≤ 1 :=
      by split <;> norm_num
    simpa [sensitivity] using sum_le_sum (s := univ) (fun i _ => h i)
  · simpa using (local_cost hq hd hw (by norm_num : (0 : ℝ) < 1)).2

theorem threshold_surface {Q : Cube I → ℝ} (hq : Poly univ d Q) (hd : 1 ≤ d) (hw : Poly univ k W)
    (zero : Bool) : weighted W (fun x => Real.sqrt (sensitivity Q zero x)) ≤
      3*C*(d : ℝ)^2*Real.sqrt ((k : ℝ)+1)*(1+Real.log (Fintype.card I)) := by
  let s := sensitivity Q zero
  let A := 3*C*(d : ℝ)^2*Real.sqrt ((k : ℝ)+1)
  have hc := C_pos
  have ha : 0 ≤ A := by unfold A; positivity
  have hs (x : Cube I) : ∃ m : ℕ, m ≤ Fintype.card I ∧ s x = m := by
    let B := univ.filter fun i => threshold zero (Q x) ≠ threshold zero (Q (toggle i x))
    refine ⟨B.card,card_le_univ _,?_⟩
    simp [s,sensitivity,B,card_filter]
  suffices ∀ n : ℕ, weighted W (fun x => Real.sqrt (min (n : ℝ) (s x))) ≤
      A*(1+Real.log n) by
    have he (x : Cube I) : min (Fintype.card I : ℝ) (s x) = s x := by
      obtain ⟨m,hm,hx⟩ := hs x
      exact min_eq_right (by rw [hx]; exact_mod_cast hm)
    simpa only [he] using this (Fintype.card I)
  intro n
  induction n with
  | zero =>
    have he (x : Cube I) : min (0 : ℝ) (s x) = 0 := by
      obtain ⟨m,_,hx⟩ := hs x; rw [hx,min_eq_left (by positivity)]
    simpa [he,weighted] using ha
  | succ n ih =>
    let b := (n : ℝ)+1
    have hb : 0 < b := by unfold b; positivity
    have hstep (x : Cube I) : Real.sqrt (min b (s x)) ≤
        Real.sqrt (min (n : ℝ) (s x)) + (1 / Real.sqrt b)*(if b ≤ s x then 1 else 0) := by
      split
      · rename_i hx
        rw [min_eq_left hx, min_eq_left (by unfold b at hx; linarith : (n : ℝ) ≤ s x),mul_one]
        have ht := Real.sqrt_le_sqrt (show (n : ℝ) ≤ b by unfold b; linarith)
        rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
        have hn : 0 ≤ (n : ℝ) := by positivity
        have he : b = n + (1 : ℝ) := rfl
        nlinarith [Real.sq_sqrt hb.le,Real.sq_sqrt hn,Real.sqrt_nonneg (n : ℝ)]
      · rename_i hx
        obtain ⟨m,_,hm⟩ := hs x
        have ht : s x ≤ n := by
          rw [hm] at hx ⊢
          unfold b at hx
          exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast not_le.mp hx : m < n+1)
        rw [min_eq_right ht,mul_zero,add_zero]
        exact Real.sqrt_le_sqrt (min_le_right ..)
    have htail : weighted W (fun x => if b ≤ s x then 1 else 0) ≤ A / Real.sqrt b := by
      simpa only [Real.sqrt_div (by positivity : (0 : ℝ) ≤ k+1),mul_div_assoc, A] using
        threshold_tail hq hd hw zero hb
    rw [Nat.cast_succ]
    refine (weighted_mono (W := W) hstep).trans ?_
    rw [weighted_step]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by positivity))).trans ?_
    rw [div_mul_div_comm,Real.mul_self_sqrt hb.le,one_mul]
    by_cases hn : n = 0
    · have he (x : Cube I) : min (0 : ℝ) (s x) = 0 := by
        obtain ⟨m,_,hx⟩ := hs x; rw [hx,min_eq_left (by positivity)]
      simp [hn,b,he,weighted]
    have hn0 : 0 < (n : ℝ) := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos hn0 hb)
    rw [Real.log_div hn0.ne' hb.ne'] at hh
    have ht : 1 / b ≤ Real.log b - Real.log n := by
      have he : (n : ℝ) / b + 1 / b = 1 := by rw [← add_div]; exact div_self hb.ne'
      linarith
    change _ ≤ A*(1+Real.log b)
    rw [show A/b = A*(1/b) by ring]
    linarith only [ih,mul_le_mul_of_nonneg_left ht ha]

end Move
#print axioms Move.local_cost
#print axioms Move.threshold_mean
#print axioms Move.threshold_surface
