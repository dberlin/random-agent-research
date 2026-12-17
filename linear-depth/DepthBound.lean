module
public import Occurrences
public import JointBound

/-! Vary the stage exponent as 1/m. A spare floor(n/m²) bits absorbs
all polynomial factors; sending m to infinity removes that loss. -/
@[expose] public section
noncomputable section
namespace JointProbes.Linear
open Separate Finset Filter
open scoped Classical
variable {X Y K : Type} {n k m c s t R T γ : ℕ} {δ ρ : ℝ} {P : Protocol X Y K R s t}

private theorem slack (e u : ℕ) (hu : 0<u) : ∀ᶠ n : ℕ in atTop, n^e ≤ 2^(n/u) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (e*u) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1/2^u by positivity))] with n hn
  change (n:ℝ)^(e*u)*(1/2:ℝ)^n < 1/2^u at hn
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hn
  have a : n^(e*u)*2^u ≤ 2^n := by exact_mod_cast hn.le
  rw [← Nat.pow_le_pow_iff_left hu.ne',← pow_mul,← pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^u by positivity)
  rw [← pow_add]
  exact a.trans (Nat.pow_le_pow_right (by decide) (by
    have b := Nat.mod_lt n hu; have z := Nat.mod_add_div n u; rw [mul_comm (n/u)]; omega))

def roundsCap (n a b γ : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => ⌈((a:ℝ)+b*roundsCap n a b γ r+n)/γ⌉₊

theorem recurrence (n a b : ℕ) (hg : 0<γ) (r : ℕ) :
    a+b*roundsCap n a b γ r+n ≤ γ*roundsCap n a b γ (r+1) ∧
    (γ:ℝ)*roundsCap n a b γ (r+1) ≤ a+b*(roundsCap n a b γ r:ℝ)+n+γ := by
  let x := (a:ℝ)+b*roundsCap n a b γ r+n
  have g : 0 < (γ:ℝ) := by positivity
  have e := (div_le_iff₀ g).mp (Nat.le_ceil (x/γ))
  have f := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ x/γ by unfold x; positivity)) g
  rw [add_mul,div_mul_cancel₀ _ g.ne',one_mul] at f
  change x ≤ _ at e
  rw [mul_comm] at e
  rw [roundsCap]
  constructor
  · unfold x at e; exact_mod_cast e
  · rw [mul_comm]; exact f.le

theorem geometric (n a b : ℕ) (hg : 0<γ) (hr : 1 ≤ ρ) (large : (b:ℝ) ≤ ρ*γ)
    (gap : 1 ≤ m*(ρ-1)) (r : ℕ) :
    (γ:ℝ)*roundsCap n a b γ r ≤ m*(a+n+(γ:ℝ))*(ρ^r-1) := by
  induction r with
  | zero => simp [roundsCap]
  | succ r ih =>
    apply (recurrence n a b hg r).2.trans
    have c := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) (roundsCap n a b γ r))
    have z := mul_le_mul_of_nonneg_left ih (show 0 ≤ ρ by linarith)
    have h := mul_le_mul_of_nonneg_right gap (show 0 ≤ (a:ℝ)+n+γ by positivity)
    rw [pow_succ]; linarith

namespace Scheme
variable [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] (d : Scheme P T δ)
include d in
theorem bound (hn : 2 ≤ n) (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1))
    (keys : Fintype.card K ≤ 2^k) (hg : 0<γ) (g₁ : n ≤ 2*γ) (g₂ : γ ≤ n)
    (hr : 1 ≤ ρ) (large : (bits n T R s:ℝ) ≤ ρ*γ)
    (gap : 1 ≤ m*(ρ-1)) (hm : 1 ≤ m) (tail : 100*(T:ℝ)^2*s*δ ≤ 1/2^γ)
    (rare : (U s t:ℝ)*R*10000 ≤ 2^n) :
    (n:ℝ)*T ≤ 4000*m*(budget n k t:ℝ)*ρ^R := by
  let a := aBits n k t
  let b := bits n T R s
  let cap := roundsCap n a b γ
  have decay (i : ℕ) (_ : i<R) : (2:ℝ)^(a+b*cap i)*(100*(T:ℝ)^2*s*δ)^cap (i+1) ≤ 1/2^n := by
    have z := pow_le_pow_left₀ (show 0 ≤ 100*(T:ℝ)^2*s*δ by have := d.pos; positivity) tail (cap (i+1))
    apply (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 2^(a+b*cap i))).trans
    rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (recurrence n a b hg i).1
  have e := d.tail_bound hn x y keys cap decay
  have f : (T:ℝ)*U s t*(R/(2:ℝ)^n) ≤ 0.0001*T := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left rare (Nat.cast_nonneg (α := ℝ) T)]
  have h : (n:ℝ)*cap R ≤ 10*m*(budget n k t:ℝ)*ρ^R := by
    have z := geometric n a b hg hr large gap R
    have q : (n:ℝ) ≤ 2*γ := by exact_mod_cast g₁
    have l : (a:ℝ)+n+γ ≤ 5*budget n k t := by
      exact_mod_cast (show a+n+γ ≤ 5*budget n k t by unfold a aBits budget; nlinarith)
    have j : (0:ℝ) < ρ := by linarith
    change (γ:ℝ)*cap R ≤ _ at z
    linarith [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) (cap R)),
      mul_le_mul_of_nonneg_right l (show 0 ≤ (m:ℝ)*ρ^R by positivity),
      show 0 ≤ (m:ℝ)*(a+n+(γ:ℝ)) by positivity]
  have low : (0.0039:ℝ)*T ≤ cap R + 0.004*t := by linarith
  have t₁ : (n:ℝ)*t ≤ (m:ℝ)*budget n k t*ρ^R := by
    have l : (n:ℝ)*t ≤ budget n k t := by exact_mod_cast (show n*t ≤ budget n k t by unfold budget; nlinarith)
    exact l.trans ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hm)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)))
  linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) n),
    show 0 ≤ (m:ℝ)*budget n k t*ρ^R by have : 0 < ρ := (by linarith); positivity]
end Scheme

def gamma (n m : ℕ) := n - 4*(n/m) - n/(m^2)
def stages (n m : ℕ) := 2^(n/m)
def ratio (m : ℕ) : ℝ := 1+(5*m+2)/((m:ℝ)^2-4*m-1)

theorem widths (hm : 10 ≤ m) (hn : 2 ≤ n) :
    0 < gamma n m ∧ n ≤ 2*gamma n m ∧ gamma n m ≤ n ∧
    4*(n/m)+n/(m^2)+gamma n m = n ∧
    1 ≤ ratio m ∧ ratio m ≤ 2 ∧ 1 ≤ m*(ratio m-1) ∧
    (n:ℝ)+n/m+n/((m:ℝ)^2) ≤ ratio m*gamma n m := by
  have a := Nat.div_mul_le_self n m
  have b := Nat.div_mul_le_self n (m^2)
  have u : 10*(n/m) ≤ n := by nlinarith
  have v : 100*(n/(m^2)) ≤ n := by nlinarith [Nat.mul_le_mul_left (n/(m^2)) (show 100 ≤ m^2 by nlinarith)]
  have eq : 4*(n/m)+n/(m^2)+gamma n m = n := by unfold gamma; omega
  have z : (10:ℝ) ≤ m := by exact_mod_cast hm
  have pos : 0 < (m:ℝ) := by linarith
  have den : 0 < (m:ℝ)^2-4*m-1 := by nlinarith
  have r : 1 ≤ ratio m := by unfold ratio; exact le_add_of_nonneg_right (by positivity)
  have r' : ratio m ≤ 2 := by
    unfold ratio; rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ den]; nlinarith
  have gap : 1 ≤ m*(ratio m-1) := by
    unfold ratio; rw [add_sub_cancel_left,← mul_div_assoc,le_div_iff₀ den]; nlinarith
  refine ⟨by omega,by omega,by omega,eq,r,r',gap,?_⟩
  have q : (n:ℝ) ≤ gamma n m + 4*((n:ℝ)/m) + n/((m:ℝ)^2) := by
    have g : (4:ℝ)*((n/m:ℕ):ℝ)+((n/m^2:ℕ):ℝ)+gamma n m = n := by exact_mod_cast eq
    have a' : ((n/m:ℕ):ℝ) ≤ n/(m:ℝ) := (le_div_iff₀ pos).mpr (by exact_mod_cast a)
    have b' : ((n/m^2:ℕ):ℝ) ≤ n/((m:ℝ)^2) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast b)
    linarith
  have l := mul_le_mul_of_nonneg_left q (show 0 ≤ ratio m by linarith)
  have f : ratio m*((n:ℝ)-4*(n/(m:ℝ))-n/((m:ℝ)^2)) = (n:ℝ)+n/m+n/((m:ℝ)^2) := by
    have e : ratio m*((m:ℝ)^2-4*m-1) = (m:ℝ)^2+m+1 := by
      rw [ratio,add_mul,div_mul_cancel₀ _ den.ne']; ring
    apply (mul_right_cancel₀ (pow_ne_zero 2 pos.ne'))
    calc
      _ = ratio m*((m:ℝ)^2-4*m-1)*n := by field_simp
      _ = _ := by rw [e]; field_simp
  linarith

theorem logarithm (hm : 10 ≤ m) (hr : R ≤ n) (ss : s ≤ n^c) (hn : 16 ≤ n)
    (sl : n^(c+3) ≤ 2^(n/(m^2))) : (bits n (stages n m) R s:ℝ) ≤ ratio m*gamma n m := by
  let T := stages n m
  have hp : 0 < T := by unfold T stages; positivity
  have h : T*R*s+1 ≤ T*n^(c+1)*2 := by
    have a : T*R*s ≤ T*n^(c+1) := by
      rw [pow_succ,mul_comm (n^c),← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) ss
    have b : 0 < T*n^(c+1) := by have : 0<n := (by omega); positivity
    omega
  have e : 2^2*(T*R*s+1) ≤ 2^(n/m+n/(m^2)) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul_left (2^(n/m)) sl)
    have v := Nat.mul_le_mul_left (T*n^(c+1)) (Nat.pow_le_pow_left hn 2)
    rw [show c+3=c+1+2 by omega,pow_add n]
    change 2^2*(T*R*s+1) ≤ T*(n^(c+1)*n^2)
    linarith [Nat.zero_le (T*n^(c+1))]
  have l : 2+Nat.clog 2 (T*R*s+1) ≤ n/m+n/(m^2) := by
    have a : 2 ≤ n/m+n/(m^2) := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_mul_of_pos_right _ (by omega)).trans e)
    have z : Nat.clog 2 (T*R*s+1) ≤ n/m+n/(m^2)-2 := by
      apply Nat.clog_le_of_le_pow
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^2)
      rw [← pow_add,Nat.add_sub_of_le a]; exact e
    omega
  have z := (widths hm (by omega : 2 ≤ n)).2.2.2.2.2.2.2
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have a : ((n/m:ℕ):ℝ) ≤ n/(m:ℝ) := (le_div_iff₀ mp).mpr (by exact_mod_cast Nat.div_mul_le_self n m)
  have b : ((n/m^2:ℕ):ℝ) ≤ n/((m:ℝ)^2) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n (m^2))
  have q : (bits n T R s:ℝ) ≤ (n:ℝ)+((n/m:ℕ):ℝ)+((n/m^2:ℕ):ℝ) := by
    exact_mod_cast (show bits n T R s ≤ n+n/m+n/m^2 by unfold bits; omega)
  change (bits n T R s:ℝ) ≤ _
  linarith

private theorem polynomial_cost (hn : 50000000 ≤ n) (ss : s ≤ n^c) (ts : t ≤ n^c)
    (hr : R ≤ n) :
    128000000000*(pool s+1)*(U s t)^3*(s+1)*(R+1) ≤ n^(8*c+10) := by
  obtain ⟨p,u,_⟩ := poly_bounds hn ts ss
  have h : 0<n := by omega
  have a : pool s+1 ≤ n^(c+2) := by
    rw [pow_succ]; nlinarith [Nat.one_le_pow (c+1) n h]
  have b : s+1 ≤ n^(c+1) := by rw [pow_succ]; nlinarith [Nat.one_le_pow c n h]
  have d : R+1 ≤ n^2 := by nlinarith
  have k : 128000000000 ≤ n^2 := by nlinarith
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul k a) (Nat.pow_le_pow_left u 3)) b) d).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right h; omega

theorem trade (m c : ℕ) (hm : 10 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R k : ℕ}, Protocol X Y K R s t → Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      Fintype.card K ≤ 2^k → s ≤ n^c → t ≤ n^c → R ≤ n →
      (n:ℝ)*stages n m ≤ 4000*m*(budget n k t:ℝ)*ratio m^R := by
  filter_upwards [eventually_ge_atTop 50000000,slack (8*c+10) (m^2) (by have : 0 < m := (by omega); positivity),
    slack (c+3) (m^2) (by have : 0 < m := (by omega); positivity)] with n hn e f
  intro X Y K _ _ _ _ _ s t R k P x y keys ss ts hr
  let T := stages n m
  let u := U s t
  let N := (2:ℝ)^n
  let δ := 128*(T:ℝ)^2*(u:ℝ)^2/N
  have hu : 0 < u := u_pos ..
  have ht : 0 < T := Nat.pow_pos (by decide)
  have Np : 0 < N := by unfold N; positivity
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨g,l,r,eq,z,_,gap,_⟩ := widths hm (by omega : 2 ≤ n)
  have poly := (polynomial_cost hn ss ts hr).trans e
  have a : 128000000000*((pool s:ℝ)+1)*(u:ℝ)^3*((s:ℝ)+1)*((R:ℝ)+1) ≤ 2^(n/(m^2)) := by exact_mod_cast poly
  have s₁ : (1:ℝ) ≤ u := by exact_mod_cast hu
  have t₁ : (1:ℝ) ≤ T := by exact_mod_cast ht
  have q : (0:ℝ) ≤ pool s := by positivity
  have u₁ : (0:ℝ) < u := by positivity
  have Nfactor : (T:ℝ)^4*2^(gamma n m)*2^(n/(m^2)) = N := by
    unfold T stages N; push_cast; rw [← pow_mul,← pow_add,← pow_add,mul_comm (n/m)]
    congr 1; omega
  have basic : 128000000000*((pool s:ℝ)+1)*(u:ℝ)^3 ≤ 2^(n/(m^2)) := by
    exact le_trans (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ (s:ℝ)+1 by simp))
      ((le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ (R:ℝ)+1 by simp)).trans a)
  have c₁ : ((pool s:ℝ)+1)*(T:ℝ)*u*δ ≤ 0.000001 := by
    have b := mul_le_mul_of_nonneg_left basic (show 0 ≤ (T:ℝ)^4*2^(gamma n m) by positivity)
    rw [Nfactor] at b
    unfold δ; rw [← mul_div_assoc,div_le_iff₀ Np]
    have le : (T:ℝ)^3 ≤ (T:ℝ)^4*2^(gamma n m) :=
      (pow_le_pow_right₀ t₁ (by decide : 3 ≤ 4)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have c := mul_le_mul_of_nonneg_right le (show 0 ≤ ((pool s:ℝ)+1)*(u:ℝ)^3 by positivity)
    linarith [show 0 ≤ ((pool s:ℝ)+1)*(T:ℝ)^3*u^3 by positivity]
  have cost : (T:ℝ)*u*δ ≤ 0.000001 := by
    linarith [mul_nonneg q (show 0 ≤ (T:ℝ)*u*δ by positivity)]
  have many : (pool s:ℝ)*u*δ ≤ 0.000001 := by
    linarith [mul_le_mul_of_nonneg_right t₁ (show 0 ≤ (pool s:ℝ)*u*δ by positivity),
      show 0 ≤ (T:ℝ)*u*δ by positivity]
  have tiny : (u:ℝ)*δ ≤ 0.000001 := by
    linarith [mul_le_mul_of_nonneg_right t₁ (show 0 ≤ (u:ℝ)*δ by positivity)]
  have room : (t:ℝ)*δ+6*T*u+3*(T:ℝ)^2*(u:ℝ)^2 < Fintype.card X*δ := by
    have eqN : (Fintype.card X:ℝ)*δ = 128*(T:ℝ)^2*(u:ℝ)^2 := by
      rw [x]; push_cast; exact mul_div_cancel₀ _ Np.ne'
    have z : (t:ℝ) ≤ u := by exact_mod_cast (show t ≤ U s t by unfold U; omega)
    have l : (1:ℝ) ≤ T*(u:ℝ) := one_le_mul_of_one_le_of_one_le t₁ s₁
    nlinarith [mul_le_mul_of_nonneg_right z dp.le,mul_le_mul_of_nonneg_right l (show 0 ≤ (T:ℝ)*u by positivity)]
  let d : Scheme P T δ := ⟨fun _ => Classical.arbitrary Y,ht,dp,tiny,many,cost,room⟩
  have rare : (u:ℝ)*R*10000 ≤ 2^n := by
    have e : 10000*(u:ℝ)*(R:ℝ) ≤ 128000000000*((pool s:ℝ)+1)*(u:ℝ)^3*((s:ℝ)+1)*((R:ℝ)+1) := by
      apply mul_le_mul _ (by simp) (by positivity) (by positivity)
      apply le_trans _ (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ (s:ℝ)+1 by simp))
      exact mul_le_mul (by linarith) (le_self_pow₀ s₁ (by decide)) (by positivity) (by positivity)
    rw [mul_comm _ (10000:ℝ),← mul_assoc]
    exact e.trans (a.trans (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self ..)))
  have tail : 100*(T:ℝ)^2*s*δ ≤ 1/2^(gamma n m) := by
    unfold δ
    rw [← mul_div_assoc,div_le_div_iff₀ Np (by positivity),one_mul,← Nfactor]
    have l' : 12800*(s:ℝ)*(u:ℝ)^2 ≤ 2^(n/(m^2)) := by
      apply le_trans _ a
      apply le_trans _ (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ (R:ℝ)+1 by simp))
      rw [mul_right_comm (12800:ℝ)]
      apply mul_le_mul _ (by simp) (by positivity) (by positivity)
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ s₁ (by decide)) (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left l' (show 0 ≤ (T:ℝ)^4*2^(gamma n m) by positivity)]
  exact d.bound (by omega) x y keys g l r z (logarithm hm hr ss (by omega) f) gap (by omega) tail rare

/-- Theorem 1, without rounding in the exponential. -/
theorem tenth (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R : ℕ}, Protocol X Y K R s t → Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      s ≤ n^c → t ≤ n^c →
      (n:ℝ)*(2:ℝ)^((n:ℝ)/10-R) ≤ 80000*(budget n (Nat.clog 2 (Fintype.card K)) t:ℝ) := by
  filter_upwards [eventually_ge_atTop 2,trade 10 c (by decide)] with n hn e
  intro X Y K _ _ _ _ _ s t R P x y ss ts
  let k := Nat.clog 2 (Fintype.card K)
  have z : (n:ℝ) ≤ budget n k t := by exact_mod_cast (show n ≤ budget n k t by unfold budget; nlinarith)
  by_cases hr : R ≤ n
  · have a := e P x y (Nat.le_pow_clog (by decide) _) ss ts hr
    have q := widths (by decide : 10 ≤ 10) hn
    have g : ratio 10 ^ R ≤ (2:ℝ)^R :=
      pow_le_pow_left₀ (by linarith [q.2.2.2.2.1]) q.2.2.2.2.2.1 R
    have f : (n:ℝ)/10 ≤ ((n/10:ℕ):ℝ)+1 := by
      have : (n:ℝ) ≤ 10*(((n/10:ℕ):ℝ)+1) := by exact_mod_cast (show n ≤ 10*(n/10+1) by omega)
      linarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) f
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_one] at h
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold stages at a; push_cast at a
    have l := mul_le_mul_of_nonneg_left g (show 0 ≤ (budget n k t:ℝ) by positivity)
    unfold k at l
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
  · have u : (n:ℝ) < R := by exact_mod_cast (by omega : n < R)
    have l : (2:ℝ)^((n:ℝ)/10-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    apply (mul_le_of_le_one_right (by positivity) l).trans
    unfold k at z; linarith

/-- The width variant permits arbitrary s in the supplied model: only each
next-address set (on the actual history of its own program) is bounded. -/
def Width (P : Protocol X Y K R s t) (w : ℕ) :=
  ∀ i j u v B b, b < R → let z := P.compare i j u v; (z.next (z.hist B b)).card ≤ w

def byWidth (P : Protocol X Y K R s t) {w : ℕ} (h : Width P w) : Protocol X Y K R (R*w) t where
  tree := P.tree
  decode := P.decode
  compare := P.compare
  rank := P.rank
  correct := P.correct
  limited := P.limited
  avoids := P.avoids
  strict := P.strict
  bounded i j u v B := by
    let p := P.compare i j u v
    suffices e : ∀ r ≤ R, (p.seen B r).card ≤ r*w from e _ le_rfl
    intro r; induction r with
    | zero => simp [Program.seen]
    | succ r ih =>
      intro l
      rw [Program.seen,Nat.succ_mul]
      exact (card_union_le ..).trans (Nat.add_le_add (ih (by omega)) (h i j u v B r l))

theorem polynomial_keys (m c : ℕ) (hm : 10 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R : ℕ}, Protocol X Y K R s t → Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      Fintype.card K ≤ 2^(n^c) → s ≤ n^(c+1) → t ≤ n^c → R ≤ n →
      (2:ℝ)^(n/m) ≤ (n:ℝ)^(c+3)*ratio m^R := by
  filter_upwards [eventually_ge_atTop (12000*m),trade m (c+1) hm] with n hn e
  intro X Y K _ _ _ _ _ s t R P x y keys ss ts hr
  have np : 0<n := by omega
  have a := e P x y keys ss (ts.trans (Nat.pow_le_pow_right np (by omega))) hr
  have z := widths hm (by omega : 2 ≤ n)
  have rp : 0 < ratio m := by linarith [z.2.2.2.2.1]
  have l : 4000*m*budget n (n^c) t ≤ n^(c+3) := by
    have q : budget n (n^c) t ≤ 3*n^(c+1) := by
      unfold budget; rw [pow_succ]
      nlinarith [Nat.one_le_pow c n np,Nat.mul_le_mul_left n ts,
        Nat.mul_le_mul_left (n^c) (show 1 ≤ n from np)]
    rw [show c+3=c+1+2 by omega,pow_add n]
    have r : 12000*m ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) _)
    linarith [Nat.mul_le_mul_left (4000*m) q,Nat.mul_le_mul_left (n^(c+1)) r]
  have l' : 4000*(m:ℝ)*(budget n (n^c) t:ℝ) ≤ (n:ℝ)^(c+3) := by exact_mod_cast l
  unfold stages at a; push_cast only [Nat.cast_pow,Nat.cast_ofNat] at a
  exact (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr np)).trans
    (a.trans (mul_le_mul_of_nonneg_right l' (by positivity)))

theorem linear_rounds (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R : ℕ} (P : Protocol X Y K R s t), Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      Fintype.card K ≤ 2^(n^c) → Width P (n^c) → t ≤ n^c →
      n/10 ≤ R + (c+3)*Nat.clog 2 n := by
  filter_upwards [eventually_ge_atTop 2,polynomial_keys 10 c (by decide)] with n hn e
  intro X Y K _ _ _ _ _ s t R P x y keys width ts
  by_cases hr : R≤n
  · have z := widths (by decide : 10 ≤ 10) hn
    have q := e (byWidth P width) x y keys (by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hr) ts hr
    have h := q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [z.2.2.2.2.1]) z.2.2.2.2.2.1 R) (by positivity))
    have p : 2^(n/10) ≤ n^(c+3)*2^R := by exact_mod_cast h
    have l := p.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) n) _))
    rw [← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1<2),mul_comm,add_comm] at l
    exact l
  · omega

/-- Pointwise formulation of the liminf bound, valid even for unbounded
R/n. Real-valued `Filter.liminf` requires an upper-bounded subsequence. -/
theorem lower_rate (c : ℕ) {y₀ : ℝ} (lt : y₀ < Real.log 2/5) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R : ℕ} (P : Protocol X Y K R s t), Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      Fintype.card K ≤ 2^(n^c) → Width P (n^c) → t ≤ n^c → y₀ < (R:ℝ)/n := by
  let ε := (Real.log 2-5*y₀)/4
  have ep : 0 < ε := by unfold ε; linarith
  obtain ⟨m,mh⟩ := exists_nat_gt (max (10:ℝ) (60/ε))
  have mp : (10:ℝ) ≤ m := (le_max_left ..).trans mh.le
  have hm : 10 ≤ m := by exact_mod_cast mp
  have den : 0 < (m:ℝ)^2-4*m-1 := by nlinarith
  have sixty : (60:ℝ) < m*ε := (div_lt_iff₀ ep).mp ((le_max_right ..).trans_lt mh)
  have logle : m*Real.log (ratio m) ≤ 5+ε := by
    have rp : 0 < ratio m := by unfold ratio; positivity
    apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos rp) (Nat.cast_nonneg m)).trans
    rw [ratio,add_sub_cancel_left,← mul_div_assoc,div_le_iff₀ den]
    have q := mul_le_mul_of_nonneg_left sixty.le (show 0 ≤ (m:ℝ)-5 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left mp ep.le]
  obtain ⟨u,uh⟩ := exists_nat_gt (max (1:ℝ) ((m:ℝ)/ε))
  have up : (1:ℝ) ≤ u := (le_max_left ..).trans uh.le
  have hu : 1 ≤ u := by exact_mod_cast up
  have mu := (div_lt_iff₀ ep).mp ((le_max_right ..).trans_lt uh)
  filter_upwards [polynomial_keys m c hm,slack (c+3) u hu,eventually_ge_atTop u] with n e a hn
  intro X Y K _ _ _ _ _ s t R P x y keys width ts
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [lt_div_iff₀ np]
  by_cases hr : R≤n
  · have h := e (byWidth P width) x y keys (by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hr) ts hr
    have small : (n:ℝ)^(c+3) ≤ (2:ℝ)^(n/u) := by exact_mod_cast a
    have rp : 0 < ratio m := by unfold ratio; positivity
    have z := Real.log_le_log (by positivity) (h.trans (mul_le_mul_of_nonneg_right small (by positivity)))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at z
    have l : (n:ℝ) ≤ (((n/m:ℕ):ℝ)+1)*m := by
      exact_mod_cast (show n ≤ (n/m+1)*m by
        rw [add_mul,one_mul,mul_comm (n/m)]; have := Nat.mod_lt n (by omega : 0<m)
        have := Nat.mod_add_div n m; omega)
    have d : (((n/u:ℕ):ℝ)+1)*m ≤ 2*(n:ℝ)*ε := by
      have q : ((n/u:ℕ):ℝ)*u ≤ n := by exact_mod_cast Nat.div_mul_le_self n u
      have g : (u:ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith [mul_le_mul_of_nonneg_right q ep.le,mul_le_mul_of_nonneg_right g ep.le,
        mul_le_mul_of_nonneg_left mu.le (show 0 ≤ ((n/u:ℕ):ℝ) by positivity)]
    have zz := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg m)
    have l₁ := mul_le_mul_of_nonneg_right l (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have d₁ := mul_le_mul_of_nonneg_right d (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have r₁ := mul_le_mul_of_nonneg_left logle (Nat.cast_nonneg R)
    have r₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr) ep.le
    have tiny := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show 0 ≤ (n:ℝ)*ε by positivity)
    have eq : (n:ℝ)*Real.log 2 = n*(5*y₀+4*ε) := by unfold ε; ring
    linarith [mul_pos np ep]
  · have r : (n:ℝ) < R := Nat.cast_lt.mpr (by omega)
    exact (mul_lt_of_lt_one_left np (by linarith [Real.log_two_lt_d9] : y₀ < 1)).trans r

#print axioms tenth
#print axioms linear_rounds
#print axioms lower_rate
#print axioms trade
#print axioms Scheme.bound
#print axioms widths
#print axioms logarithm
end JointProbes.Linear
