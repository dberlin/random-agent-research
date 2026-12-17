module
public import PrimePeriods

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Finset Real
open scoped Classical

abbrev periodOf (U : Finset ℕ) := ∏ p ∈ U, p
abbrev harmonic (U : Finset ℕ) := ∑ p ∈ U, 1 / (p:ℝ)
def shell (U : Finset ℕ) (x : ℕ) := ∏ p ∈ U, (1 + |basis p x|)

variable {U Q : Finset ℕ} {L : Finset (Finset ℕ)} {b : Finset ℕ → ℝ} {c : ℕ → ℝ} {C : ℝ}

theorem shell_ge (U : Finset ℕ) (x : ℕ) : 1 ≤ shell U x :=
  by
    simpa [shell] using prod_le_prod₀ (s := U) (f := fun _ => (1:ℝ)) (g := fun p => 1+|basis p x|)
      (fun _ _ => zero_le_one) (fun _ _ => by simp)

theorem shell_mono (h : Q ⊆ U) (x : ℕ) : shell Q x ≤ shell U x :=
  by
    unfold shell
    rw [← prod_sdiff h]
    exact le_mul_of_one_le_left (zero_le_one.trans (shell_ge Q x)) (shell_ge (U \ Q) x)

theorem period_shell (U : Finset ℕ) : Period (periodOf U) (shell U) := by
  intro x y e
  exact prod_congr rfl fun p hp => by rw [(period_basis p).mono (dvd_prod_of_mem _ hp) e]

theorem period_pos (hu : ∀ p ∈ U, Nat.Prime p) : 0 < periodOf U :=
  prod_pos fun p hp => (hu p hp).pos

theorem period_split {q : ℕ} (hu : ∀ p ∈ U, Nat.Prime p) (hq : q ∈ U)
    {f g : ℕ → ℝ} (hf : Period q f) (hg : Period (periodOf (U.erase q)) g) :
    avg (periodOf U) (fun x => f x * g x) = avg q f * avg (periodOf (U.erase q)) g := by
  have sub (p) (h : p ∈ U.erase q) := hu p (mem_erase.mp h).2
  have cop : Nat.Coprime q (periodOf (U.erase q)) := Nat.Coprime.prod_right fun p h =>
    (Nat.coprime_primes (hu q hq) (sub p h)).mpr (mem_erase.mp h).1.symm
  rw [show periodOf U = q * periodOf (U.erase q) from (mul_prod_erase U (fun p => p) hq).symm]
  exact avg_mul (hu q hq).pos (period_pos sub) cop hf hg

theorem hit_bounds (q n : ℕ) : 0 ≤ hit q n ∧ hit q n ≤ 1 := by
  unfold hit; split <;> simp

theorem basis_bound {q : ℕ} (hq : Nat.Prime q) (x : ℕ) : |basis q x| ≤ 1 := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [basis,abs_div,abs_of_pos (by linarith : (0:ℝ)<q-1),div_le_iff₀ (by linarith)]
  unfold hit; split <;> rw [abs_le] <;> constructor <;> linarith

theorem shell_local {q : ℕ} (hq : Nat.Prime q) (r : ℕ) :
    avg q (fun x => (1+|basis q x|)^r) ≤ exp (4^(r+1)*(1/(q:ℝ))) := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq' : (0:ℝ) < q := by linarith
  let a : ℝ := 1 / (q-1:ℝ)
  have h1 : (0:ℝ) < q-1 := by linarith
  have ha : a ≤ 1 := (div_le_iff₀ h1).mpr (by linarith)
  have ha' : 0 ≤ a := by unfold a; exact div_nonneg zero_le_one (by linarith)
  have step : (1+a)^r ≤ 1 + 2^r*a := by
    have aux (n : ℕ) : (1+a)^n ≤ 1 + (2^n-1)*a := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+a),
          mul_nonneg (sub_nonneg.mpr (show 1 ≤ (2:ℝ)^n from one_le_pow₀ (by norm_num)))
            (show 0 ≤ a-a^2 by nlinarith)]
    linarith [aux r]
  have hpoint (x : ℕ) : (1+|basis q x|)^r ≤ (1+2^r*a) + 2^r*hit q x := by
    by_cases h : q ∣ x
    · have : (1+|basis q x|)^r ≤ (2:ℝ)^r := pow_le_pow_left₀ (by positivity) (by linarith [basis_bound hq x]) _
      simp only [hit,h,ite_true,mul_one]
      exact this.trans (le_add_of_nonneg_left (by positivity))
    · simpa [basis,hit,h,abs_of_nonneg ha',← show a = 1/(q-1:ℝ) from rfl] using step
  refine (avg_mono q hpoint).trans ?_
  have ha2 : a ≤ 2*(1/(q:ℝ)) := by unfold a; field_simp; nlinarith
  have H : avg q (fun x => 1+2^r*a + 2^r*hit q x) = 1+2^r*a + 2^r*(1/q:ℝ) := by
    conv_rhs => rw [← avg_hit hq.pos,← avg_smul,← avg_const hq.pos (1+2^r*a)]
    simp only [avg,sum_add_distrib,add_div]
  rw [H]
  apply le_trans _ (add_one_le_exp _)
  have hh : (2:ℝ)^r ≤ 4^r := by gcongr; norm_num
  rw [pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ (2:ℝ)^r),
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/(q:ℝ)),show 0 ≤ 4^r*(1/(q:ℝ)) by positivity]

theorem shell_moment (hu : ∀ p ∈ U, Nat.Prime p) (r : ℕ) :
    avg (periodOf U) (fun x => shell U x ^ r) ≤ exp (4^(r+1)*harmonic U) := by
  induction U using Finset.induction_on with
  | empty => simp [avg,shell,periodOf,harmonic]
  | @insert q U hq ih =>
    have h := hu q (mem_insert_self _ _)
    have hu' (p) (hp : p ∈ U) := hu p (mem_insert_of_mem hp)
    have he (x) : shell (insert q U) x ^ r = (1+|basis q x|)^r * shell U x ^ r := by
      rw [shell,prod_insert hq,mul_pow]; rfl
    simp_rw [he]
    have eq := period_split hu (mem_insert_self q U) (f := fun x => (1+|basis q x|)^r)
      (g := fun x => shell U x ^ r) (fun _ _ hx => by dsimp; rw [period_basis q hx])
      (by rw [erase_insert hq]; exact fun _ _ hx => by dsimp; rw [period_shell U hx])
    rw [eq,erase_insert hq,harmonic,sum_insert hq,mul_add,exp_add]
    exact mul_le_mul (shell_local h r) (ih hu') (div_nonneg (sum_nonneg fun x _ =>
      pow_nonneg (zero_le_one.trans (shell_ge U x)) _) (Nat.cast_nonneg _)) (exp_pos _).le

theorem weight_bound (ha : ∀ a ∈ L, a ⊆ U) (hb : ∀ a ∈ L, |b a| ≤ 1) (x : ℕ) :
    weight L b x ≤ shell U x ^ 2 := by
  rw [weight, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [shell,prod_one_add]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (show L ⊆ U.powerset from fun a h => mem_powerset.mpr (ha a h)) (fun _ _ _ => by positivity)))
  intro a h
  rw [abs_mul,abs_prod]
  exact mul_le_of_le_one_left (by positivity) (hb a h)

theorem test_bound (pq : ∀ q ∈ Q, Nat.Prime q) (hc : 0 ≤ C) (hcq : ∀ q ∈ Q, |c q| ≤ C) (x : ℕ) :
    |test Q c x| ≤ C * shell Q x := by
  unfold test
  have sum_le (A : Finset ℕ) : 1 + ∑ p ∈ A, |basis p x| ≤ shell A x := by
    induction A using Finset.induction_on with
    | empty => simp [shell]
    | @insert p A hp ih =>
      rw [sum_insert hp,shell,prod_insert hp]
      change _ ≤ (1+_) * shell A x
      nlinarith only [ih,mul_le_mul_of_nonneg_left (shell_ge A x) (abs_nonneg (basis p x))]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans (sum_le Q)) hc)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (pq p hp).two_le
  have hp' : (0:ℝ)<p := by linarith
  have e : 1/(p:ℝ) - hit p x = ((p-1:ℝ)/p)*basis p x := by
    rw [basis]; have : (0:ℝ)<p-1 := by linarith
    field_simp
  rw [abs_mul,e,abs_mul]
  exact mul_le_mul (hcq p hp) (mul_le_of_le_one_left (abs_nonneg _)
    (by rw [abs_div,abs_of_pos hp',div_le_iff₀ hp',abs_le]; constructor <;> linarith)) (by positivity) hc

#print axioms shell_moment
end LeastPrimeBitBounds
