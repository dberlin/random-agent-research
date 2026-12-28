module

public import Contraction

@[expose] public section

/-! The same finite law works simultaneously on every input. Each round uses
fresh uniform coefficients and reuses the remaining tape in the two subtrees. -/
namespace LeakyCovers.Locate
open Finset Real
open scoped Classical
noncomputable section
universe u
variable {I : Type u} {G : Type*} {J : Type} [Fintype J] {f : Input I → G}

def loss (g h : G) : ℝ := if g = h then 0 else 1

private lemma terminal (C : Catalog f J) (w : J → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ i, ∀ x, loss (C.label i) (f x) ≤ ratio w (C.name x) := by
  obtain ⟨i, _, best⟩ := exists_max_image univ w ⟨C.name (fun _ => false), mem_univ _⟩
  refine ⟨i, fun x => ?_⟩
  have hj := hw (C.name x)
  rw [ratio, le_div_iff₀ hj]
  unfold loss
  split
  · linarith [single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ (C.name x))]
  · rename_i h
    have ne : i ≠ C.name x := fun e => h (by rw [e, C.exact])
    have sum : w i + w (C.name x) ≤ ∑ j, w j := by
      have hs := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ {i, C.name x})
        (fun j _ _ => (hw j).le)
      simpa [ne] using hs
    linarith [best _ (mem_univ (C.name x))]

variable [Fintype I] [DecidableEq I]

/-- The source of randomness is fixed before any weights, reply or input. -/
theorem adaptive (C : Catalog f J) (n : ℕ) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (_ : Nonempty Ω),
      ∀ w : J → ℝ, (∀ i, 0 < w i) → ∃ play : Ω → Search I G n,
        ∀ x, (∑ r, loss ((play r).run x) (f x)) ≤
          (Fintype.card Ω : ℝ) * (163/192 : ℝ)^n * ratio w (C.name x) := by
  induction n with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, ?_⟩
    intro w hw
    obtain ⟨i, hi⟩ := terminal C w hw
    exact ⟨fun _ => .done (C.label i), fun x => by simpa [Search.run] using hi x⟩
  | succ n ih =>
    obtain ⟨Ω, fo, no, run⟩ := ih
    refine ⟨Coins I × Ω, inferInstance, inferInstance, ?_⟩
    intro w hw
    obtain ⟨S, p, member, side⟩ := separate C w hw
    obtain ⟨yes, hy⟩ := run (update w p true) (update_pos hw p true)
    obtain ⟨no, hn⟩ := run (update w p false) (update_pos hw p false)
    refine ⟨fun r => .step S r.1 (yes r.2) (no r.2), fun x => ?_⟩
    let k := (Fintype.card Ω : ℝ) * (163/192 : ℝ)^n
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ v : Coins I, k * ratio (update w p (decide (ask S v x = target S v))) (C.name x) := by
        refine sum_le_sum fun v _ => ?_
        by_cases e : ask S v x = target S v
        · simpa [Search.run, e, k] using hy x
        · simpa [Search.run, e, k] using hn x
      _ ≤ k * ((Fintype.card (Coins I) : ℝ) * (163/192 * ratio w (C.name x))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (contract w p _ hw (side _) S x (member x)) (by
          unfold k; positivity)
      _ = _ := by rw [Fintype.card_prod, Nat.cast_mul, pow_succ]; unfold k; ring

/-- Use zero rounds for a single leaf. Otherwise round the exponential decay
budget up to an integer; all logarithms in the query bound are binary. -/
theorem rounds (M : ℕ) (hm : 0 < M) : ∃ n : ℕ, (n:ℝ) ≤ 28 * logb 2 M ∧
    (163/192 : ℝ)^n * (M-1 : ℝ) ≤ 1/6 := by
  by_cases e : M = 1
  · exact ⟨0, by simp [e], by norm_num [e]⟩
  have h : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have hp : 0 < (M:ℝ)-1 := by linarith
  have l : 1 ≤ logb 2 M := by
    simpa using logb_le_logb_of_le (b := (2:ℝ)) (by norm_num) (show (0:ℝ) < 2 by norm_num) h
  have l2 : log (M:ℝ) ≤ logb 2 M := by
    calc
      _ = logb 2 M * log 2 := by
        rw [logb, div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
      _ ≤ _ := mul_le_of_le_one_right (by linarith) (by linarith [log_two_lt_d9])
  have hb : log (6*((M:ℝ)-1)) ≤ 4 * logb 2 M := by
    rw [log_mul (by norm_num) hp.ne']
    have t := log_le_log hp (show (M:ℝ)-1 ≤ M by linarith)
    have six : log 6 ≤ 3 := by
      have h6 := log_le_log (show (0:ℝ) < 6 by norm_num) (show (6:ℝ) ≤ 2^3 by norm_num)
      rw [log_pow] at h6
      norm_num at h6
      linarith [log_two_lt_d9]
    linarith
  let a := 192/29 * log (6*((M:ℝ)-1))
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (log_nonneg (by linarith))
  refine ⟨⌈a⌉₊, ?_, ?_⟩
  · have ceil := Nat.ceil_lt_add_one ha
    unfold a at *
    linarith
  · have he : (163/192 : ℝ)^⌈a⌉₊ ≤ exp (-log (6*((M:ℝ)-1))) := by
      have small : (163/192:ℝ) ≤ exp (-29/192) := by linarith [add_one_le_exp (-29/192)]
      refine (pow_le_pow_left₀ (by norm_num) small _).trans ?_
      rw [← exp_nat_mul, exp_le_exp]
      have hc := Nat.le_ceil a
      unfold a at *
      linarith
    rw [exp_neg, exp_log (by positivity)] at he
    exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by field_simp)

/-- Query rounds and two-message rounds share the same random seed. -/
structure Simulation (f : Input I → G) (n : ℕ) where
  Ω : Type u
  [finite : Fintype Ω]
  [inhabited : Nonempty Ω]
  query : Ω → Search I G n
  protocol : Ω → Exchange I G n
  parity_error : ∀ x, (∑ r, loss ((query r).run x) (f x)) ≤ (Fintype.card Ω : ℝ) / 6
  public_error : ∀ x y, (∑ r, loss ((protocol r).run x y) (f (xorInput x y))) ≤
    (Fintype.card Ω : ℝ) / 6

theorem simulate (t : Tree I G) : ∃ n : ℕ, Nonempty (Simulation t.run n) ∧
    5 * (n:ℝ) ≤ 140 * logb 2 t.leaves ∧ 10 * (n:ℝ) ≤ 280 * logb 2 t.leaves := by
  obtain ⟨J, fj, hj, ⟨C⟩⟩ := catalog t
  obtain ⟨n, hn, err⟩ := rounds t.leaves t.leaves_pos
  obtain ⟨Ω, fo, no, strategy⟩ := adaptive C n
  obtain ⟨play, ok⟩ := strategy (fun _ => 1) (fun _ => zero_lt_one)
  have good (x) : (∑ r, loss ((play r).run x) (t.run x)) ≤ (Fintype.card Ω : ℝ) / 6 := by
    apply (ok x).trans
    simp only [ratio, sum_const, card_univ, nsmul_eq_mul, mul_one, hj, div_one, mul_assoc]
    exact (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _)).trans_eq (by ring)
  exact ⟨n, ⟨⟨Ω, play, fun r => (play r).public, good, fun x y => by
    simpa only [Search.public_run] using good (xorInput x y)⟩⟩, by linarith, by linarith⟩

/-- Theorem 4, including the same exact tree and the two cover bounds. -/
theorem cover_simulation {T : Type*} [Fintype T] {a : T → Term I G} {w : T → ℝ} {A ρ : ℝ}
    (h : Cover a w f ρ) (hA : ∑ i, w i ≤ A) :
    ∃ (t : Tree I G) (n : ℕ), (∀ x, t.run x = f x) ∧ Nonempty (Simulation f n) ∧
      5 * (n:ℝ) ≤ 140 * logb 2 t.leaves ∧
      140 * logb 2 t.leaves ≤ 13300 * (draws A ρ : ℝ) * (logb 2 (2+A))^2 ∧
      10 * (n:ℝ) ≤ 280 * logb 2 t.leaves ∧
      280 * logb 2 t.leaves ≤ 26600 * (draws A ρ : ℝ) * (logb 2 (2+A))^2 := by
  obtain ⟨t, run, _, ub⟩ := exactTree h hA
  obtain ⟨n, sim, query, bits⟩ := simulate t
  rw [funext run] at sim
  exact ⟨t, n, run, sim, query, by linarith, bits, by linarith⟩

end
end LeakyCovers.Locate
