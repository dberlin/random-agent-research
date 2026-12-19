module
public import Source

@[expose] public section

namespace CriticalMemory
noncomputable section
open Real

namespace Ensemble

variable {α β : Type} [Fintype α] [Fintype β]

private def avg (f : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

private lemma avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (by positivity)

private lemma avg_const [Nonempty α] (v : ℝ) : avg (fun _ : α => v) = v := by
  simp [avg]

private lemma avg_le [Nonempty α] {f : α → ℝ} {v : ℝ} (h : ∀ a, f a ≤ v) : avg f ≤ v :=
  (avg_mono (g := fun _ => v) h).trans_eq (avg_const v)

private lemma avg_add (f g : α → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

private lemma avg_mul (x : ℝ) (f : α → ℝ) : avg (fun a => x * f a) = x * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_left_comm]

private lemma avg_sum (f : α → β → ℝ) : avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma avg_comm (f : α → β → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

private lemma avg_equiv (e : β ≃ α) (f : α → ℝ) : avg f = avg (fun b => f (e b)) := by
  unfold avg
  rw [e.sum_comp f, Fintype.card_congr e]

private lemma avg_prod (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
    ← Finset.mul_sum, mul_assoc]

/-- After fixing every entry except `j`, the second lookup is still uniform. -/
private lemma avg_pair_le [DecidableEq α] [Nonempty β] {i j : α} (hij : i ≠ j)
    (f : β → β → ℝ) {v : ℝ} (h : ∀ b, avg (f b) ≤ v) :
    avg (fun r : α → β => f (r i) (r j)) ≤ v := by
  rw [avg_equiv (Equiv.piSplitAt j (fun _ => β)).symm, avg_prod, avg_comm]
  apply avg_le
  intro r
  simp only [Equiv.piSplitAt_symm_apply, dite_eq_right hij]
  exact h _

private lemma exists_le_avg [Nonempty α] (f : α → ℝ) : ∃ a, f a ≤ avg f := by
  have he : ∑ a, f a ≤ ∑ _ : α, avg f := by simp [avg]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  exact ⟨a, ha⟩

private lemma avg_expect (p : Source) (n : ℕ) (f : α → Word → ℝ) :
    avg (fun a => expect p n (f a)) = expect p n (fun xs => avg (fun a => f a xs)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [expect, mean, avg_sum, avg_mul, ih]

private lemma avg_log_le [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 < f a) {v : ℝ}
    (h : avg f ≤ exp v) : avg (fun a => log (f a)) ≤ v := by
  calc
    _ ≤ avg (fun a => exp (-v) * f a + (v - 1)) := by
      apply avg_mono
      intro a
      have ht := log_le_sub_one_of_pos (mul_pos (exp_pos (-v)) (hf a))
      rw [log_mul (exp_pos _).ne' (hf a).ne', log_exp] at ht
      linarith
    _ ≤ v := by
      rw [avg_add, avg_mul, avg_const]
      have ht := mul_le_mul_of_nonneg_left h (exp_pos (-v)).le
      rw [← exp_add, neg_add_cancel, exp_zero] at ht
      linarith

variable {S : Type}

private abbrev Table (S : Type) := (S → Bool) × (S × Bool → S)
private abbrev Tape (S : Type) (n : ℕ) := Fin n → Table S

private def pack (d : Table S) : Layer S := (d.1, fun s b => d.2 (s, b))

private def appendTable (S : Type) (n : ℕ) : Table S × Tape S n ≃ Tape S (n + 1) :=
  Fin.snocEquiv (fun _ => Table S)

/-- The last table is used first because machine time counts down. -/
private def machine : {n : ℕ} → Tape S n → Machine S
  | 0, _ => fun _ => (fun _ => false, fun s _ => s)
  | n+1, d =>
    let pair := (appendTable S n).symm d
    Function.update (machine pair.2) n (pack pair.1)

variable (p : Source)

private lemma like_update (T : Machine S) (k : ℕ) (d : Layer S) (n : ℕ) (hn : n ≤ k)
    (s t : S) (xs : Word) : like p (Function.update T k d) n s t xs = like p T n s t xs := by
  induction n generalizing s t xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [like, Function.update_of_ne (Nat.ne_of_lt hn), ih (Nat.le_of_succ_le hn)]

private def obs (x : Letter) (b a d : Bool) : ℝ :=
  if x.2 then (if (b ^^ d) = (x.1 ^^ a) then 2 else 0) else 1

private lemma obs_nonneg (x : Letter) (b a d : Bool) : 0 ≤ obs x b a d := by
  unfold obs
  split_ifs <;> norm_num

private lemma like_nonneg (T : Machine S) (n : ℕ) (s t : S) (xs : Word) :
    0 ≤ like p T n s t xs := by
  induction n generalizing s t xs with
  | zero => exact zero_le_one
  | succ n ih =>
    cases xs with
    | nil => exact zero_le_one
    | cons x xs =>
      rw [like]
      exact Finset.sum_nonneg fun b _ => mul_nonneg
        (mul_nonneg (wt_pos p b).le (obs_nonneg x b _ _)) (ih _ _ _)

private lemma like_pos (T : Machine S) (n : ℕ) (s : S) (xs : Word) :
    0 < like p T n s s xs := by
  induction n generalizing s xs with
  | zero => exact zero_lt_one
  | succ n ih =>
    cases xs with
    | nil => exact zero_lt_one
    | cons x xs =>
      rw [like]
      refine Finset.sum_pos' (fun b _ => mul_nonneg
        (mul_nonneg (wt_pos p b).le (obs_nonneg x b _ _)) (like_nonneg p T n _ _ xs))
        ⟨x.1, Finset.mem_univ _, ?_⟩
      simp only [ite_true]
      exact mul_pos (fac_pos p x) (ih _ xs)

variable [Fintype S] [DecidableEq S]

private def L (n : ℕ) (xs : Word) (s t : S) : ℝ :=
  avg (fun d : Tape S n => like p (machine d) n s t xs)

private lemma L_step (n : ℕ) (x : Letter) (xs : Word) (s t : S) :
    L p (n+1) (x :: xs) s t =
      ∑ b : Bool, avg (fun q : S → Bool => avg (fun r : S × Bool → S =>
        wt p b * obs x b (q s) (q t) * L p n xs (r (s, x.1)) (r (t, b)))) := by
  unfold L
  rw [avg_equiv (appendTable S n), avg_prod, avg_prod]
  simp only [machine, Equiv.symm_apply_apply, like, Function.update_self, pack,
    like_update p _ _ _ n le_rfl, avg_sum, avg_mul, obs]

variable [Nonempty S]

private lemma avg_obs (x : Letter) (b a : Bool) : avg (obs x b a) = 1 := by
  rcases x with ⟨i, r⟩
  cases r <;> cases b <;> cases a <;> cases i <;> norm_num [avg, obs, Fintype.sum_bool]

/-- Every distinct edge contributes at most its prior weight times the uniform
suffix bound. Only a shared edge needs a diagonal correction. -/
private lemma term_le (x : Letter) (s t : S) (b : Bool) (F : S → S → ℝ) {B D : ℝ}
    (hB : 0 ≤ B) (hrow : ∀ i, avg (F i) ≤ B) (hdiag : ∀ i, F i i ≤ D) :
    avg (fun q : S → Bool => avg (fun r : S × Bool → S =>
      wt p b * obs x b (q s) (q t) * F (r (s, x.1)) (r (t, b)))) ≤
      wt p b * B + if s = t ∧ x.1 = b then fac p x * D else 0 := by
  by_cases he : s = t ∧ x.1 = b
  · rw [ite_eq_left he]
    rcases he with ⟨rfl, rfl⟩
    apply avg_le
    intro q
    apply avg_le
    intro r
    simp only [obs, ite_true]
    exact (mul_le_mul_of_nonneg_left (hdiag _) (fac_pos p x).le).trans
      (le_add_of_nonneg_left (mul_nonneg (wt_pos p _).le hB))
  rw [ite_eq_right he, add_zero]
  have hne : (s, x.1) ≠ (t, b) := fun e => he (Prod.mk.inj e)
  have hr := avg_pair_le hne F hrow
  calc
    _ ≤ avg (fun q : S → Bool => wt p b * obs x b (q s) (q t) * B) := by
      apply avg_mono
      intro q
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_left hr (mul_nonneg (wt_pos p _).le (obs_nonneg _ _ _ _))
    _ ≤ wt p b * B := by
      by_cases hst : s = t
      · subst t
        have hb : b ≠ x.1 := fun e => he ⟨rfl, e.symm⟩
        apply avg_le
        intro q
        simp only [obs, Bool.xor_left_inj, ite_eq_right hb]
        split
        · simpa using mul_nonneg (wt_pos p b).le hB
        · simp
      · apply avg_pair_le hst (fun a d => wt p b * obs x b a d * B)
        intro a
        simp only [mul_assoc, mul_comm (obs x b a _) B, avg_mul, avg_obs, mul_one, le_refl]

private lemma layer_le (n : ℕ) (x : Letter) (xs : Word) (s t : S) {B D : ℝ}
    (hB : 0 ≤ B) (hrow : ∀ i : S, avg (L p n xs i) ≤ B)
    (hdiag : ∀ i : S, L p n xs i i ≤ D) :
    L p (n+1) (x :: xs) s t ≤ B + if s = t then fac p x * D else 0 := by
  rw [L_step]
  apply (Finset.sum_le_sum fun b _ => term_le p x s t b (L p n xs) hB hrow hdiag).trans
  rw [Finset.sum_add_distrib]
  have hw : ∑ b : Bool, wt p b * B = B := by simp [wt]; ring
  rw [hw]
  by_cases he : s = t <;> simp [he]

private lemma gain_nonneg (h c : ℝ) (xs : Word) : 0 ≤ gain p h c xs := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (le_max_left _ _) (ih _)

private lemma step_cost (h c z : ℝ) :
    z + clip h (c - z) ≤ c + max 0 (z - c) := by
  unfold clip
  apply (add_le_add_right (min_le_right h (max 0 (c - z))) z).trans
  rcases le_total c z with he | he
  · rw [max_eq_left (sub_nonpos.mpr he), max_eq_right (sub_nonneg.mpr he)]
    linarith
  · rw [max_eq_right (sub_nonneg.mpr he), max_eq_left (sub_nonpos.mpr he)]
    linarith

private lemma grow (A d : ℝ) (hA : 0 ≤ A) : A + d * A ≤ A * exp d := by
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp d) hA]

private lemma bounds {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hw : h + 2 * u ≤ log (Fintype.card S)) (n : ℕ) (xs : Word)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ h) (s : S) :
    L p n xs s s ≤ exp (c + u) * exp (gain p h c xs + n * exp (-u)) ∧
    avg (L p n xs s) ≤ exp (gain p h c xs + n * exp (-u)) := by
  induction n generalizing xs c s with
  | zero =>
    have hg := gain_nonneg p h c xs
    unfold L
    simp only [like, avg_const, Nat.cast_zero, zero_mul, add_zero, ← exp_add, one_le_exp_iff]
    exact ⟨by linarith, hg⟩
  | succ n ih =>
    cases xs with
    | nil =>
      unfold L
      simp only [like, avg_const, gain, zero_add, ← exp_add, one_le_exp_iff]
      constructor <;> positivity
    | cons x xs =>
      let d := exp (-u)
      let c' := clip h (c - z p x)
      let B := exp (gain p h c' xs + n * d)
      let A := exp (gain p h c (x :: xs) + n * d)
      have hA : 0 ≤ A := (exp_pos _).le
      have hc₀ : 0 ≤ c' := le_min hh (le_max_left _ _)
      have hc₁ : c' ≤ h := min_le_left _ _
      have hs (i : S) := ih xs c' hc₀ hc₁ i
      have hBA : B ≤ A := by
        unfold B A c'
        rw [gain, exp_le_exp]
        linarith [le_max_left (0 : ℝ) (z p x - c)]
      have hf : fac p x * (exp (c' + u) * B) ≤ exp (c + u) * A := by
        have hz : fac p x = exp (z p x) := (exp_log (fac_pos p x)).symm
        unfold A B c'
        rw [hz, gain, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith [step_cost h c (z p x)]
      have hL (t : S) : L p (n+1) (x :: xs) s t ≤
          A + if s = t then exp (c + u) * A else 0 := by
        apply (layer_le p n x xs s t (B := B) (D := exp (c' + u) * B)
          (exp_pos _).le (fun i => (hs i).2) (fun i => (hs i).1)).trans
        exact add_le_add hBA (by split <;> first | exact hf | exact le_rfl)
      have htime : exp (gain p h c (x :: xs) + (↑(n+1) : ℝ) * exp (-u)) = A * exp d := by
        unfold A d
        rw [← exp_add, Nat.cast_succ]
        congr 1
        ring
      rw [htime]
      constructor
      · have hd : 1 ≤ d * exp (c + u) := by
          unfold d
          rw [← exp_add, one_le_exp_iff]
          linarith
        have hl := hL s
        rw [ite_eq_left rfl] at hl
        apply hl.trans
        rw [← mul_assoc]
        apply le_trans _ (grow _ d (mul_nonneg (exp_pos _).le hA))
        nlinarith only [mul_le_mul_of_nonneg_right hd hA]
      · apply (avg_mono hL).trans
        rw [avg_add, avg_const]
        apply le_trans _ (grow A d hA)
        apply add_le_add_right
        have hcard : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
        have hwidth : (Fintype.card S : ℝ)⁻¹ * exp (c + u) ≤ d := by
          rw [inv_mul_le_iff₀ hcard]
          calc
            _ ≤ exp (log (Fintype.card S) + -u) := exp_le_exp.mpr (by linarith)
            _ = _ := by rw [exp_add, exp_log hcard]
        unfold avg
        rw [Fintype.sum_ite_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hwidth hA

end Ensemble

open Ensemble in
/-- A deterministic machine selected from independent uniform tables, for the
specified starting state. Width and all buffer costs use natural logarithms. -/
theorem direct (p : Source) {W : ℕ} (n : ℕ) (s : Fin W) {h u : ℝ}
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hw : h + 2 * u ≤ Real.log W) :
    ∃ T : Machine (Fin W), divergence p T n s ≤
      expect p n (gain p h 0) + u + n * Real.exp (-u) := by
  let : Nonempty (Fin W) := ⟨s⟩
  have hw' : h + 2 * u ≤ log (Fintype.card (Fin W)) := by simpa using hw
  obtain ⟨d, hd⟩ := exists_le_avg (fun d : Tape (Fin W) n => divergence p (machine d) n s)
  refine ⟨machine d, hd.trans ?_⟩
  unfold divergence
  rw [avg_expect]
  calc
    _ ≤ expect p n (fun xs => gain p h 0 xs + u + n * exp (-u)) := by
      apply expect_mono
      intro xs
      apply avg_log_le _ (fun d => like_pos p (machine d) n s xs)
      have hl := (bounds p hh hu hw' n xs 0 le_rfl hh s).1
      rw [← exp_add] at hl
      apply hl.trans
      exact exp_le_exp.mpr (by linarith)
    _ = _ := by simp only [expect_add, expect_const]

end
end CriticalMemory
