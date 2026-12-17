module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Finset

def avg (N : ℕ) (f : ℕ → ℝ) := (∑ n ∈ range N, f n) / N

def hit (q n : ℕ) : ℝ := if q ∣ n then 1 else 0

def basis (q n : ℕ) : ℝ := (1 - q * hit q n) / (q - 1 : ℝ)

def weight (A : Finset (Finset ℕ)) (b : Finset ℕ → ℝ) (n : ℕ) :=
  (∑ a ∈ A, b a * ∏ p ∈ a, basis p n)^2

def test (Q : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) := ∑ q ∈ Q, c q * (1 / (q : ℝ) - hit q n)

def Period (M : ℕ) (f : ℕ → ℝ) := ∀ ⦃x y : ℕ⦄, x ≡ y [MOD M] → f x = f y

variable {M N : ℕ} {f g : ℕ → ℝ}

theorem Period.mono (hf : Period M f) (hd : M ∣ N) : Period N f :=
  fun _ _ e => hf (e.of_dvd hd)

theorem Period.shift (hf : Period M f) (s : ℕ) : Period M (fun x => f (x+s)) :=
  fun _ _ e => hf (e.add_right s)

theorem period_hit (p : ℕ) : Period p (hit p) := by
  intro x y e
  simp only [hit, Nat.dvd_iff_mod_eq_zero, show x % p = y % p from e]

theorem period_basis (p : ℕ) : Period p (basis p) := by
  intro x y e
  rw [basis, basis, period_hit p e]

theorem avg_hit (hn : 0 < N) : avg N (hit N) = 1 / (N:ℝ) := by
  unfold avg
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp [hit]
  intro i hi h
  exact ite_eq_right fun d => (mem_range.mp hi).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) d)

theorem avg_mul (hm : 0 < M) (hn : 0 < N) (h : M.Coprime N)
    (hf : Period M f) (hg : Period N g) :
    avg (M*N) (fun x => f x * g x) = avg M f * avg N g := by
  have eq : (∑ x ∈ range (M*N), f x * g x) =
      ∑ z ∈ range M ×ˢ range N, f z.1 * g z.2 := by
    refine sum_nbij' (fun x => (x%M,x%N))
      (fun z => (Nat.chineseRemainder h z.1 z.2).val) ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hn)⟩
    · exact fun _ _ => mem_range.mpr (Nat.chineseRemainder_lt_mul h _ _ hm.ne' hn.ne')
    · intro x hx
      let t := Nat.chineseRemainder h (x%M) (x%N)
      have e : t.val ≡ x [MOD M*N] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨t.property.1.trans (Nat.mod_mod _ _),t.property.2.trans (Nat.mod_mod _ _)⟩
      exact e.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ hm.ne' hn.ne') (mem_range.mp hx)
    · rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      exact Prod.ext (Eq.trans (Nat.chineseRemainder h x y).property.1 (Nat.mod_eq_of_lt (mem_range.mp hx)))
        (Eq.trans (Nat.chineseRemainder h x y).property.2 (Nat.mod_eq_of_lt (mem_range.mp hy)))
    · intro x _
      exact congrArg₂ (· * ·) (hf (Nat.mod_mod x M).symm) (hg (Nat.mod_mod x N).symm)
  unfold avg
  rw [eq,sum_product, ← sum_mul_sum, Nat.cast_mul, div_mul_div_comm]

theorem avg_const (hn : 0 < N) (a : ℝ) : avg N (fun _ => a) = a := by
  simp only [avg,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem avg_shift (_hn : 0 < N) (hf : Period N f) (s : ℕ) :
    avg N (fun x => f (x+s)) = avg N f := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    unfold avg
    congr 1
    have h := sum_range_succ' (fun x => f (x+s)) N
    rw [sum_range_succ, Nat.zero_add, hf (show N+s ≡ s [MOD N] by simp [Nat.ModEq])] at h
    simpa only [Nat.add_succ, Nat.succ_add] using (add_right_cancel h).symm

theorem avg_bound {C : ℝ} (hn : 0 < N) (h : ∀ n, |f n| ≤ C) : |avg N f| ≤ C := by
  rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => h x)).trans ?_)
  simp [mul_comm]

theorem blocks (hf : Period M f) (k r : ℕ) :
    ∑ x ∈ range (k*M+r), f x = k * (∑ x ∈ range M, f x) + ∑ x ∈ range r, f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_comm (k*M), add_assoc, sum_range_add]
    have eq (x : ℕ) : f (M+x) = f x := hf (by simp [Nat.ModEq])
    simp_rw [eq, ih, Nat.cast_succ]
    ring

theorem avg_extend (hm : 0 < M) (hn : 0 < N) (hd : M ∣ N) (hf : Period M f) :
    avg N f = avg M f := by
  obtain ⟨k,rfl⟩ := hd
  rw [avg,avg,mul_comm M k,← Nat.add_zero (k*M),blocks hf]
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  simp only [range_zero,sum_empty,add_zero,Nat.cast_mul]
  field_simp

theorem interval_error {C : ℝ} (hm : 0 < M) (hn : 0 < N) (hd : M ∣ N)
    (hf : Period M f) (hc : ∀ n, |f n| ≤ C) (L : ℕ) :
    |(∑ x ∈ range L, f x) - L * avg N f| ≤ 2*M*C := by
  rw [avg_extend hm hn hd hf]
  have hh : (∑ x ∈ range M, f x) = M * avg M f := by rw [avg]; field_simp
  have hc' := (abs_nonneg _).trans (hc 0)
  have he := Nat.mod_add_div L M
  rw [mul_comm, add_comm] at he
  generalize hk : L/M = k at he
  generalize hr : L%M = r at he
  have hr' : (r:ℝ) ≤ M := by exact_mod_cast (hr ▸ (Nat.mod_lt L hm).le : r ≤ M)
  rw [← he,blocks hf,hh]
  push_cast
  rw [show k * ((M:ℝ)*avg M f) + (∑ x ∈ range r, f x) - (k*M+r)*avg M f =
    (∑ x ∈ range r, f x) - r*avg M f by ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r),two_mul,add_mul]
  refine add_le_add ((abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => hc x)).trans ?_))
    (mul_le_mul hr' (avg_bound hm hc) (abs_nonneg _) (Nat.cast_nonneg _))
  simpa using mul_le_mul_of_nonneg_right hr' hc'

theorem avg_sum {ι : Type} (N : ℕ) (I : Finset ι) (F : ι → ℕ → ℝ) :
    avg N (fun x => ∑ i ∈ I, F i x) = ∑ i ∈ I, avg N (F i) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem avg_mono (N : ℕ) (h : ∀ x, f x ≤ g x) : avg N f ≤ avg N g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_smul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg N (fun x => c * f x) = c * avg N f := by rw [avg,avg,← mul_sum,mul_div_assoc]

theorem abs_avg_le (N : ℕ) (f : ℕ → ℝ) : |avg N f| ≤ avg N (fun x => |f x|) := by
  rw [avg, avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)

theorem period_weight (U : Finset ℕ) {A : Finset (Finset ℕ)}
    (ha : ∀ a ∈ A, a ⊆ U) (b : Finset ℕ → ℝ) : Period (∏ p ∈ U, p) (weight A b) := by
  intro x y e
  unfold weight
  exact congrArg (· ^ 2) (sum_congr rfl fun a h => congrArg (b a * ·)
    (prod_congr rfl fun p hp => (period_basis p).mono (dvd_prod_of_mem _ (ha a h hp)) e))

#print axioms avg_mul
end LeastPrimeBitBounds
