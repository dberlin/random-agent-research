module

public import TermIsolation

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation
open Finset
open scoped Classical

/-- Zero-based index of the scale with inclusion probability 2^(-(j+1)). -/
def levels (M : ℕ) := Nat.clog 2 (2*M)

def rate (j : ℕ) : ℝ := 1/2^(j+1)

lemma levels_pos {M : ℕ} (h : 0 < M) : 0 < levels M := Nat.clog_pos (by decide) (by omega)

lemma rate_mem (j : ℕ) : 0 ≤ rate j ∧ rate j ≤ 1 := by
  unfold rate
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩

lemma choose_scale {K M : ℕ} (hk : 0 < K) (h : K ≤ M) :
    ∃ j ∈ range (levels M), 1/4 ≤ (K:ℝ)*rate j ∧ (K:ℝ)*rate j ≤ 1/2 := by
  let j := levels K - 1
  have hj : j+1 = levels K := Nat.sub_add_cancel (levels_pos hk)
  have max : levels K ≤ levels M := Nat.clog_mono_right 2 (by omega)
  have lo : 2^j < 2*K := Nat.pow_pred_clog_lt_self _ (by omega)
  have hi : 2*K ≤ 2^(j+1) := by rw [hj]; exact Nat.le_pow_clog (by decide) _
  have lo' : (2:ℝ)^j < 2*K := by exact_mod_cast lo
  have hi' : 2*(K:ℝ) ≤ 2^(j+1) := by exact_mod_cast hi
  refine ⟨j,mem_range.mpr (by omega),?_⟩
  rw [rate,mul_one_div]
  constructor
  · rw [le_div_iff₀ (by positivity),pow_succ]
    linarith only [lo']
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hi']

variable {J : Type} [Fintype J]

def avg (f : Cube J → ℝ) : ℝ :=
  (∑ j ∈ range (levels (Fintype.card J)), ∑ s, law (rate j) s * f s) / levels (Fintype.card J)

lemma avg_nonneg {f : Cube J → ℝ} (hf : ∀ s, 0 ≤ f s) : 0 ≤ avg f := by
  exact div_nonneg (sum_nonneg fun j _ => sum_nonneg fun s _ =>
    mul_nonneg (positive (rate_mem j).1 (rate_mem j).2 s) (hf s)) (Nat.cast_nonneg _)

lemma avg_le {f : Cube J → ℝ} (hf : ∀ s, f s ≤ 1) (hj : 0 < Fintype.card J) : avg f ≤ 1 := by
  have h : (0:ℝ) < levels (Fintype.card J) := by exact_mod_cast levels_pos hj
  apply (div_le_one h).mpr
  refine le_trans (b:=∑ _j ∈ range (levels (Fintype.card J)), (1:ℝ)) (sum_le_sum ?_) (by simp)
  intro j _
  have a := rate_mem j
  exact (sum_le_sum fun s _ => mul_le_of_le_one_right (positive a.1 a.2 s) (hf s)).trans_eq
    (mass (J:=J) (rate j))

lemma avg_isolation (T : Finset J) (ht : T.Nonempty) (f : Cube J → ℝ) (nn : ∀ s, 0 ≤ f s)
    (single : ∀ s, (hits T s).card = 1 → 1/9 ≤ f s) :
    1/(72*levels (Fintype.card J)) ≤ avg f := by
  have pos := card_pos.mpr ht
  obtain ⟨j,hj,hlo,hhi⟩ := choose_scale pos (card_le_univ T)
  have a := rate_mem j
  have h := probability T (rate j) a.1 a.2 hlo hhi
  rw [← div_div,avg]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ s, law (rate i) s*f s)
    (fun i _ => sum_nonneg fun s _ => mul_nonneg (positive (rate_mem i).1 (rate_mem i).2 s) (nn s)) hj)
  refine le_trans (b:=(∑ s, if (hits T s).card = 1 then law (rate j) s else 0) * (1/9))
    (by linarith only [h]) ?_
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  split
  · exact mul_le_mul_of_nonneg_left (single s (by assumption)) (positive a.1 a.2 s)
  · rw [zero_mul]; exact mul_nonneg (positive a.1 a.2 s) (nn s)

end PartialComposition.Isolation
