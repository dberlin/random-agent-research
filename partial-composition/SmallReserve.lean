module

public import WholeCube

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Smooth

/-- Extra precision units for the composition, shared across all scales. -/
def limit (d j m : ℕ) := k d j + m / 4^(j+1)

def rest (j m a : ℕ) := m - a * 4^(j+1)

lemma rest_le (j m a : ℕ) : m ≤ a * 4^(j+1) + rest j m a := by unfold rest; omega

lemma spent (d j m a : ℕ) (h : a ≤ limit d j m) :
    a * 4^(j+1) + rest j m a ≤ k d j * 4^(j+1) + m := by
  have h' := Nat.mul_le_mul_right (4^(j+1)) h
  rw [limit,add_mul] at h'
  have pay := Nat.div_mul_le_self m (4^(j+1))
  unfold rest
  omega

lemma price (d j m a b : ℕ) (h : a ≤ limit d j m) :
    a*(b*4^(j+1)) + b*rest j m a + 8*b*(d/4^(j+1)) ≤ b*m + 8*b*(d/4^j) := by
  have step := Nat.mul_le_mul_left b (spent d j m a h)
  rw [mul_add,mul_add,mul_left_comm b a,mul_left_comm b (k d j)] at step
  have room := charge d j b
  omega

lemma last (d j m : ℕ) : m ≤ (limit d j m + 1)*4^(j+1) := by
  have h := Nat.lt_mul_div_succ m (by positivity : 0 < 4^(j+1))
  rw [mul_comm] at h
  exact h.le.trans (Nat.mul_le_mul_right _ (by unfold limit; omega))

lemma stop (d m : ℕ) : k d (d+m) = 0 ∧ m ≤ 4^(d+m+1) := by
  have s : d+m < 4^(d+m) := Nat.lt_pow_self (by decide : 1 < 4)
  have a : d < 16^(d+m) := by
    exact lt_of_le_of_lt (Nat.le_add_right ..) (Nat.lt_pow_self (by decide : 1 < 16))
  refine ⟨Nat.div_eq_of_lt a,?_⟩
  rw [pow_succ]
  omega

/-- Mass of the Taylor coefficients after discounting the portion of
    precision paid at this step. -/
lemma geometric {q : ℝ} (l : 0 ≤ q) (h : q ≤ 1/2) (N : ℕ) :
    ∑ a ∈ range N, q^a ≤ 1+2*q := by
  induction N with
  | zero => rw [range_zero,sum_empty]; linarith
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',← mul_sum,pow_zero]
    nlinarith only [l,h,mul_le_mul_of_nonneg_left ih l]

def ratio (j : ℕ) := 2 / R j

def reach (j : ℕ) (g : ℝ) := R j * g^(4^(j+1) : ℕ)

lemma ratio_mem (j : ℕ) : 0 ≤ ratio j ∧ ratio j ≤ 1/2 := by
  have h := large j
  unfold ratio
  exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma reach_le (j : ℕ) {g : ℝ} (hg : 1 ≤ g) : 1 ≤ reach j g :=
  one_le_mul_of_one_le_of_one_le (by linarith [large j]) (one_le_pow₀ hg)

lemma discount (j a : ℕ) {g : ℝ} (hg : 1 ≤ g) :
    (2 / reach j g)^a * g^(a*4^(j+1)) = ratio j ^ a := by
  have gp : 0 < g := by linarith
  rw [reach,ratio,mul_comm a,pow_mul,← mul_pow,div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity)]

lemma tail_price (d j m : ℕ) {b g : ℝ} (hb : 0 ≤ b) (hg : 1 ≤ g) :
    b*2^(k d j+1) * (2/reach j g)^(limit d j m+1) * g^m ≤ b*u j/256 := by
  have hp : 0 < g := by linarith
  have hR : 0 < reach j g := by linarith [reach_le j hg]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (last d j m)) (by positivity)) ?_
  rw [mul_assoc (b*_),discount j _ hg]
  obtain ⟨lo,hi⟩ := ratio_mem j
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lo (by linarith)
    (show k d j+1 ≤ limit d j m+1 from Nat.succ_le_succ (Nat.le_add_right ..)))
    (by positivity)).trans (drop_error j d b hb)

end PartialComposition.SmallError
