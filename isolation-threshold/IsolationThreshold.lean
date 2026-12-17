import Decision
import Cover
import Parity

/-! The finite form of the reduction. For an arbitrary verifier on n input
bits and q witness bits it constructs one nonuniform circuit of the form
OR of integer thresholds of agreements of two evaluations of the pruner.
No certificate or hidden truth bit is supplied when the input varies. -/
namespace Half
open Finset
noncomputable section

abbrev Trials (n : ℕ) := Fin (4 * (n + 1))
abbrev Levels (q : ℕ) := Fin (q + 3)
abbrev Hashes (n q : ℕ) := ∀ j : Levels q, Trials n → HashSeed q j.val
abbrev Source (n q : ℕ) := Tag n × Levels q × Trials n
abbrev Judge (n q d : ℕ) (Ω : Type) := Hashes n q → Pruner d (Source n q) (Tag q) Ω
abbrev Advice (n q d : ℕ) (Ω : Type) := Test d (Source n q) (Tag q) Ω

variable {n q d : ℕ} {Ω : Type}

def restricted (V : Tag n → Tag q → Prop) (h : Hashes n q) (u : Source n q) (w : Tag q) :=
  V u.1 w ∧ keep q u.2.1.val (h u.2.1 u.2.2) w = true

def sourceBits (n q : ℕ) := n + (q+3) + 4*(n+1)

theorem source_bound (n q : ℕ) : Fintype.card (Source n q) ≤ 2 ^ sourceBits n q := by
  simp only [sourceBits, Source, Tag, Levels, Trials, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le))

/-- A single hardwired family of affine filters simultaneously covers every input. -/
theorem vv (V : Tag n → Tag q → Prop) : ∃ h : Hashes n q, ∀ x, (∃ w, V x w) →
    ∃ j t, ∃! w, restricted V h (x,j,t) w := by
  classical
  let s := fun x => univ.filter (V x)
  obtain ⟨h, ok⟩ := hash_cover (q := q) (n := n) (hashLaw q) (keep q)
    (fun j _ => keep_av q j) (fun j _ => keep_pair_av q j) s
    (by simp [Tag])
    (fun x => (card_le_univ (s x)).trans_eq (by simp [Tag]))
  refine ⟨h, ?_⟩
  rintro x ⟨v,hv⟩
  obtain ⟨j,t,ht⟩ := ok x ⟨v, by simp [s, hv]⟩
  obtain ⟨w, hw⟩ := card_eq_one.mp ht
  have he (u : Tag q) : restricted V h (x,j,t) u ↔ u = w := by
    have e := Finset.ext_iff.mp hw u
    simpa only [s, mem_filter, mem_univ, true_and, mem_singleton, restricted] using e
  exact ⟨j,t,w,(he w).mpr rfl,fun u hu => (he u).mp hu⟩

/-- The final decision rule is an OR of 4(n+1)(q+3) threshold gates. -/
def accepts (pr : Judge n q d Ω) (h : Hashes n q) (l : List (Advice n q d Ω))
    (k : ℕ) (x : Tag n) : Prop :=
  ∃ j : Levels q, ∃ t : Trials n, k ≤ votes (pr h) l (x,j,t)

/-- Inverse margin A gives an explicit polynomial number of votes per gate. -/
def repetitions (d A : ℕ) := 16 * (16 * d^2 * A)^2

def listBound (n q d A : ℕ) := repetitions d A * (sourceBits n q + sourceBits n q + 1)

/-- No success on singleton or larger solution sets is assumed. -/
theorem exact_two_to_decision [Fintype Ω]
    (V : Tag n → Tag q → Prop) (ρ : Law Ω) (pr : Judge n q d Ω)
    {A : ℕ} (hA : 2 ≤ A) (hd : 2*A < 2^d)
    (success : ∀ h, Successful (restricted V h) (fun _ => false) ρ (pr h) (1/2 + 1/(A:ℝ))) :
    ∃ (h : Hashes n q) (l : List (Advice n q d Ω)) (k : ℕ),
      l.length ≤ listBound n q d A ∧ k ≤ l.length + 1 ∧
      ∀ x, accepts pr h l k x ↔ ∃ w, V x w := by
  have ha : 2 ≤ (A:ℝ) := by exact_mod_cast hA
  have hd' : 2 * (A:ℝ) < (2:ℝ)^d := by exact_mod_cast hd
  have hd0 : 0 < d := by
    by_contra! h
    have hzero : d = 0 := by omega
    rw [hzero, pow_zero] at hd
    omega
  have ha0 : 0 < (A:ℝ) := by linarith
  let γ := 1 / (16 * (d:ℝ)^2 * A)
  have he : 1/(A:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ha
  have hm : 2 < (2:ℝ)^d * (1/(A:ℝ)) := by rw [← mul_div_assoc, mul_one]; exact (lt_div_iff₀ ha0).mpr hd'
  have hg : 16 * (d:ℝ)^2 * γ ≤ 1/(A:ℝ) := by unfold γ; apply le_of_eq; field_simp
  have hg0 : 0 < γ := by unfold γ; positivity
  have hg1 : γ ≤ 1 := by
    have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd0
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 16 * (d:ℝ)^2 * A)).mpr
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (d:ℝ))]
  have ht : 16 ≤ (repetitions d A : ℝ) * γ^2 := by
    unfold repetitions γ
    push_cast
    apply le_of_eq
    field_simp
  obtain ⟨h, cover⟩ := vv V
  obtain ⟨l,k,hl,hk,yes,no⟩ := promise_decision (restricted V h) (fun _ => false) ρ (pr h)
    he hm hg hg0 hg1 (source_bound n q) ht (success h)
  refine ⟨h,l,k,hl,hk,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨j,t,hjt⟩
    by_contra hex
    exact (no (x,j,t) (fun w hw => hex ⟨w,hw.1⟩)).not_ge hjt
  · intro hex
    obtain ⟨j,t,hjt⟩ := cover x hex
    exact ⟨j,t,yes _ hjt⟩

/-- One uniform random affine equation attains 1/2 on every distinct pair. -/
theorem attain_half (x y : Tag q) (h : x ≠ y) :
    (hashLaw q 1).av (fun r => cut (keep q 1 r x) (keep q 1 r y)) = 1/2 := by
  let b (v : Bool) : ℝ := if v then 1 else 0
  have e (u v : Bool) : cut u v = b u + b v - 2 * b (u && v) := by
    cases u <;> cases v <;> norm_num [cut, b]
  have a := keep_av q 1 x
  have c := keep_av q 1 y
  have f := keep_pair_av q 1 x y h
  simp only [Law.av, e, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, b] at *
  simp only [mul_left_comm _ (2:ℝ), ← mul_sum]
  linarith

end
end Half
