import Switching

namespace Half
open Finset
noncomputable section

variable {X I A : Type} [Fintype I] [Fintype A] {q n : ℕ}

private theorem dyadic_level (m : ℕ) (hm : 0 < m) (hq : m ≤ 2^q) :
    ∃ j : Fin (q+3), 1/4 ≤ (m : ℝ) * (1/2)^j.val ∧ (m : ℝ) * (1/2)^j.val ≤ 1/2 := by
  induction q with
  | zero =>
    have : m = 1 := by simp at hq; omega
    exact ⟨⟨1, by decide⟩, by norm_num [this]⟩
  | succ q ih =>
    by_cases h : m ≤ 2^q
    · obtain ⟨j, hj⟩ := ih h
      exact ⟨⟨j.val, by omega⟩, hj⟩
    refine ⟨⟨q+2, by omega⟩, ?_⟩
    change 1/4 ≤ (m : ℝ) * (1/2)^(q+2) ∧ (m : ℝ) * (1/2)^(q+2) ≤ 1/2
    have lo : (2:ℝ)^q ≤ m := by exact_mod_cast (le_of_not_ge h)
    have hi : (m:ℝ) ≤ 2^(q+1) := by exact_mod_cast hq
    rw [pow_succ] at hi
    rw [pow_add, one_div (2:ℝ), inv_pow]
    have hp : 0 < (2:ℝ)^q := by positivity
    have a := mul_le_mul_of_nonneg_right lo (inv_nonneg.mpr hp.le)
    have b := mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hp.le)
    have c := mul_inv_cancel₀ hp.ne'
    constructor <;> linarith

/-- For a count N, the indicator of N ≠ 1 is at most (N-1)². -/
private theorem miss_bound (ρ : Law A) (keep : A → X → Bool) (p : ℝ)
    (one : ∀ x, ρ.av (fun r => if keep r x then 1 else 0) = p)
    (two : ∀ x y, x ≠ y → ρ.av (fun r => if keep r x && keep r y then 1 else 0) = p^2)
    (s : Finset X) (h : 1/4 ≤ (s.card : ℝ) * p ∧ (s.card : ℝ) * p ≤ 1/2) :
    ρ.av (fun r => if (s.filter fun x => keep r x).card = 1 then 0 else 1) ≤ 13/16 := by
  classical
  let z (x : X) (r : A) : ℝ := if keep r x then 1 else 0
  let N (r : A) : ℝ := ∑ x ∈ s, z x r
  have first : ρ.av N = s.card * p := by
    unfold N Law.av
    simp only [mul_sum]
    rw [sum_comm]
    change ∑ x ∈ s, ρ.av (z x) = _
    simp [z, one]
  have pair (x y : X) : ρ.av (fun r => z x r * z y r) ≤ p^2 + if x = y then p else 0 := by
    have e : (fun r => z x r * z y r) = (fun r => if keep r x && keep r y then (1:ℝ) else 0) := by
      funext r
      unfold z
      cases keep r x <;> cases keep r y <;> simp
    rw [e]
    by_cases he : x = y
    · subst y
      simp only [Bool.and_self, one, ite_true]
      linarith [sq_nonneg p]
    · rw [two x y he, ite_eq_right he, add_zero]
  have second : ρ.av (fun r => N r ^ 2) ≤ (s.card * p)^2 + s.card * p := by
    calc
      _ = ∑ x ∈ s, ∑ y ∈ s, ρ.av (fun r => z x r * z y r) := by
        unfold N Law.av
        simp only [sq, sum_mul]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, (p^2 + if x = y then p else 0) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => pair x y
      _ = _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq]
        rw [sum_congr (s₁ := s) (s₂ := s) (f := fun x => if x ∈ s then p else 0)
          (g := fun _ => p) rfl (fun _ hx => ite_eq_left hx), sum_const, nsmul_eq_mul]
        ring
  have major := ρ.mono (f := fun r => if (s.filter fun x => keep r x).card = 1 then 0 else 1)
      (g := fun r => N r ^ 2 - N r - N r - (-1)) (by
    intro r
    have e : N r = ((s.filter fun x => keep r x).card : ℝ) := sum_boole _ _
    rw [e]
    generalize (s.filter fun x => keep r x).card = m
    split
    · next hm => norm_num [hm]
    · next hm =>
        by_cases hz : m = 0
        · norm_num [hz]
        have h2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        nlinarith)
  rw [ρ.sub, ρ.sub, ρ.sub, ρ.const, first] at major
  nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

/-- Four trials per input bit suffice to make the expected number of misses below one. -/
private theorem simultaneous_hits (ρ : Law A) (hit : I → A → Prop) [∀ i, DecidablePred (hit i)]
    (hi : Fintype.card I ≤ 2^n)
    (h : ∀ i, ρ.av (fun a => if hit i a then 0 else 1) ≤ 13/16) :
    ∃ v : Fin (4*(n+1)) → A, ∀ i, ∃ t, hit i (v t) := by
  classical
  let T := Fin (4*(n+1))
  let ν := copies T ρ
  let miss (i : I) (v : T → A) : ℝ := if ∃ t, hit i (v t) then 0 else 1
  have each (i : I) : ν.av (miss i) ≤ (1/2:ℝ)^(n+1) := by
    let f (a : A) : ℝ := if hit i a then 0 else 1
    have split_miss (v : T → A) : miss i v = ∏ t, f (v t) := by
      unfold miss
      split
      · next ht =>
          obtain ⟨t, ht⟩ := ht
          exact (prod_eq_zero (mem_univ t) (show f (v t) = 0 from ite_eq_left ht)).symm
      · next ht => exact (prod_eq_one fun t _ => ite_eq_right fun ht' => ht ⟨t,ht'⟩).symm
    have hf : 0 ≤ ρ.av f := by
      apply le_trans (ρ.const 0).symm.le
      exact ρ.mono fun a => by unfold f; split <;> norm_num
    calc
      _ = ∑ v : T → A, ∏ t, ρ.wt (v t) * f (v t) := by
        simp only [ν, Law.av, copies, split_miss, prod_mul_distrib]
      _ = (ρ.av f)^(4*(n+1)) := by
        rw [← Fintype.prod_sum (κ := fun _ : T => A) (fun _ a => ρ.wt a * f a)]
        simp [Law.av, T]
      _ ≤ (13/16:ℝ)^(4*(n+1)) := pow_le_pow_left₀ hf (h i) _
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have upper : ν.av (fun v => ∑ i, miss i v) < 1 := by
    rw [← Law.sum_av ν miss]
    apply lt_of_le_of_lt (sum_le_sum fun i _ => each i)
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hc : (Fintype.card I : ℝ) ≤ 2^n := by exact_mod_cast hi
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  by_contra hn
  refine upper.not_ge ((ν.const 1).symm.le.trans (ν.mono ?_))
  intro v
  have no : ¬ ∀ i, ∃ t, hit i (v t) := fun hv => hn ⟨v,hv⟩
  obtain ⟨i, hi'⟩ := not_forall.mp no
  have e : miss i v = 1 := ite_eq_right hi'
  exact e.symm.le.trans (single_le_sum (f := fun k => miss k v)
    (fun k _ => by unfold miss; split <;> norm_num) (mem_univ i))

/-- A deterministic rectangular list of at most (q+3)·4(n+1) filters, chosen once
    for the whole family. Empty sets impose no constraint. -/
theorem hash_cover {R : ℕ → Type} [∀ j, Fintype (R j)] (ρ : ∀ j, Law (R j))
    (keep : ∀ j, R j → X → Bool)
    (one : ∀ j, j ≤ q+2 → ∀ x, (ρ j).av (fun r => if keep j r x then 1 else 0) = (1/2:ℝ)^j)
    (two : ∀ j, j ≤ q+2 → ∀ x y, x ≠ y →
      (ρ j).av (fun r => if keep j r x && keep j r y then 1 else 0) = ((1/2:ℝ)^j)^2)
    (s : I → Finset X) (hi : Fintype.card I ≤ 2^n) (hs : ∀ i, (s i).card ≤ 2^q) :
    ∃ seeds : ∀ j : Fin (q+3), Fin (4*(n+1)) → R j.val, ∀ i, (s i).Nonempty →
      ∃ j : Fin (q+3), ∃ t, ((s i).filter fun x => keep j.val (seeds j t) x).card = 1 := by
  classical
  let good (j : Fin (q+3)) (i : I) := 1/4 ≤ ((s i).card:ℝ) * (1/2)^j.val ∧
    ((s i).card:ℝ) * (1/2)^j.val ≤ 1/2
  let hit (j : Fin (q+3)) (i : I) (r : R j.val) := good j i →
    ((s i).filter fun x => keep j.val r x).card = 1
  have level (j : Fin (q+3)) : ∃ v : Fin (4*(n+1)) → R j.val, ∀ i, ∃ t, hit j i (v t) := by
    apply simultaneous_hits (ρ j.val) (hit j) hi
    intro i
    by_cases hg : good j i
    · have hj : j.val ≤ q+2 := by omega
      simp only [hit, hg, true_implies]
      exact miss_bound (ρ j.val) (keep j.val) _ (one _ hj) (two _ hj) (s i) hg
    · norm_num [hit, hg, Law.const]
  obtain ⟨seeds, ok⟩ := Classical.axiomOfChoice level
  refine ⟨seeds, fun i h => ?_⟩
  obtain ⟨j,hj⟩ := dyadic_level _ (card_pos.mpr h) (hs i)
  obtain ⟨t,ht⟩ := ok j i
  exact ⟨j,t,ht hj⟩

end
end Half
