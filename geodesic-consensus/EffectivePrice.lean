module

public import DictionaryQuota
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace GeodesicConsensus.EffectivePrice
open Finset Filter PhysicalMenu CyclicPricing DisjointPricing
open scoped Classical

/-! Two bounded integer searches. Put `D = 2nt`, `d = 32D`. Round
`y = 2^(1-j/t)-1` down on the `1/d` grid. Then round up the negative
log price using an integer-power comparison. We only need a factor of
two of precision in the *D-th power* of the first approximation. -/

def scale (n t : ℕ) := 2*n*t
def grid (D : ℕ) := 32*D

def rootIndex (D t j : ℕ) : ℕ :=
  let d := grid D
  Nat.findGreatest (fun u => (d+u)^t ≤ d^t * 2^(t-j)) d

def logIndex (D t j : ℕ) : ℕ :=
  let u := rootIndex D t j
  Nat.findGreatest (fun v => u^D * 2^(v*j) ≤ (grid D)^D) (5*D)

/-- Executable price. Both searches and both output integers use only
natural arithmetic; no decisions on real numbers occur here. -/
def numerator (n t j : ℕ) := logIndex (scale n t) t j + 1

def supplied (n t j : ℕ) : ℚ := (numerator n t j : ℚ) / (2*n)

variable {D n t j : ℕ}

theorem rootIndex_le (D t j : ℕ) : rootIndex D t j ≤ grid D := Nat.findGreatest_le _

theorem numerator_le (n t j : ℕ) : numerator n t j ≤ 10*n*t+1 := by
  have h : logIndex (scale n t) t j ≤ 5 * scale n t := Nat.findGreatest_le _
  unfold numerator
  rw [show 10*n*t = 5 * scale n t by unfold scale; ring]
  omega

/-- Bounds on the operands of every comparison, including unsuccessful
ones. The bit exponents and both search ranges are polynomial in `n,t`. -/
theorem comparison_bounds (hj : j ≤ t) (D : ℕ) :
    (∀ u ≤ grid D, (grid D+u)^t ≤ 2^((grid D+1)*t) ∧
      (grid D)^t * 2^(t-j) ≤ 2^((grid D+1)*t)) ∧
    (∀ v ≤ 5*D, (rootIndex D t j)^D * 2^(v*j) ≤ 2^((grid D+5*t)*D) ∧
      (grid D)^D ≤ 2^((grid D+5*t)*D)) := by
  have h : grid D ≤ 2^grid D := Nat.lt_two_pow_self.le
  constructor
  · intro u hu
    constructor
    · rw [pow_mul]
      apply Nat.pow_le_pow_left _ t
      rw [pow_succ]
      omega
    · apply (Nat.mul_le_mul (Nat.pow_le_pow_left h t)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le t j))).trans
      rw [← pow_mul, ← pow_add, add_mul, one_mul]
  · intro v hv
    have b := Nat.pow_le_pow_left h D
    constructor
    · apply (Nat.mul_le_mul ((Nat.pow_le_pow_left (rootIndex_le D t j) D).trans b)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hv hj))).trans
      rw [← pow_mul, ← pow_add, show grid D * D + 5 * D * t = (grid D+5*t)*D by ring]
    · apply b.trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

noncomputable section

private def y (t j : ℕ) := (2:ℝ)^(1-(j:ℝ)/t) - 1

private lemma y_range (ht : 0 < t) (cap : 8*j ≤ 7*t) :
    1/16 ≤ y t j ∧ y t j ≤ 1 := by
  have tp : (0:ℝ) < t := by positivity
  have h : (j:ℝ)/t ≤ 7/8 := by
    rw [div_le_iff₀ tp]
    linarith only [show 8*(j:ℝ) ≤ 7*t by exact_mod_cast cap]
  have lo : (17:ℝ)/16 ≤ 2^((1:ℝ)/8) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 17/16)
      (by positivity : (0:ℝ) ≤ 2^((1:ℝ)/8)) (by decide : (8:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have left := lo.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show (1:ℝ)/8 ≤ 1-(j:ℝ)/t by linarith))
  have right := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (sub_le_self 1 (by positivity : (0:ℝ) ≤ (j:ℝ)/t))
  rw [Real.rpow_one] at right
  unfold y
  constructor <;> linarith

private lemma root_iff (ht : 0 < t) (hj : j ≤ t) (d u : ℕ) :
    (d+u)^t ≤ d^t * 2^(t-j) ↔ (u:ℝ) ≤ d * y t j := by
  have eq : ((2:ℝ)^(1-(j:ℝ)/t))^t = 2^(t-j) := by
    have tp : (0:ℝ) < t := by positivity
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), sub_mul, one_mul,
      div_mul_cancel₀ _ tp.ne', ← Nat.cast_sub hj, Real.rpow_natCast]
  have iff : (d+u)^t ≤ d^t * 2^(t-j) ↔
      ((d:ℝ)+u)^t ≤ (d:ℝ)^t * (2:ℝ)^(t-j) := by norm_cast
  rw [iff, ← eq, ← mul_pow, pow_le_pow_iff_left₀ (by positivity) (by positivity) ht.ne']
  unfold y
  constructor <;> intro h <;> linarith

private lemma root_interval (ht : 0 < t) (cap : 8*j ≤ 7*t) (D : ℕ) :
    (rootIndex D t j:ℝ) ≤ grid D * y t j ∧
      grid D * y t j < (rootIndex D t j:ℝ)+1 := by
  have le : j ≤ t := by omega
  obtain ⟨low,up⟩ := y_range ht cap
  have pos : 0 < y t j := by linarith
  let d := grid D
  let P := fun u : ℕ => (d+u)^t ≤ d^t * 2^(t-j)
  have zero : P 0 := (root_iff ht le d 0).mpr (by simp; positivity)
  constructor
  · exact (root_iff ht le d _).mp (Nat.findGreatest_spec (P := P) (Nat.zero_le d) zero)
  · by_contra! bad
    have bound := bad.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) up)
    have succ : rootIndex D t j + 1 ≤ d := by exact_mod_cast bound
    have pass : P (rootIndex D t j + 1) := (root_iff ht le d _).mpr (by push_cast; exact bad)
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self (rootIndex D t j)) succ pass

/-- After raising the rounded root to the power used by the log search,
at most one binary digit of log accuracy has been lost. -/
private lemma root_power (hd : 0 < D) (ht : 0 < t) (cap : 8*j ≤ 7*t) :
    let u := rootIndex D t j
    let d := grid D
    d ≤ 32*u ∧ ((d:ℝ) * y t j)^D / 2 ≤ (u:ℝ)^D ∧ (u:ℝ)^D ≤ ((d:ℝ) * y t j)^D := by
  have dp : (1:ℝ) ≤ D := by exact_mod_cast hd
  have lo := (y_range ht cap).1
  obtain ⟨up,down⟩ := root_interval ht cap D
  have large : 2*(D:ℝ) ≤ grid D * y t j := by
    unfold grid
    push_cast
    linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg D)]
  have denom : (0:ℝ) < 2*D := by positivity
  let a : ℝ := 1/(2*D)
  have small : a ≤ 1 := (div_le_one denom).mpr (by linarith)
  have lower : 1/2 ≤ (1 + -a)^D := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -a) D)
    unfold a
    field_simp
    norm_num
  have cost : 1 ≤ grid D * y t j * a := by
    unfold a
    rw [← mul_div_assoc, mul_one]
    exact (one_le_div denom).mpr large
  have approx : grid D * y t j * (1 + -a) ≤ (rootIndex D t j:ℝ) := by
    linarith only [cost,down]
  refine ⟨?_,?_,pow_le_pow_left₀ (by positivity) up D⟩
  · have du : D ≤ rootIndex D t j := by
      exact_mod_cast (show (D:ℝ) ≤ rootIndex D t j by linarith only [dp,large,down])
    exact Nat.mul_le_mul_left _ du
  · have yp : 0 ≤ y t j := by linarith
    rw [div_eq_mul_one_div]
    apply (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ ((grid D:ℝ) * y t j)^D)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) approx D

private lemma log_search (hd : 0 < D) (ht : 0 < t) (hj : 0 < j) (cap : 8*j ≤ 7*t) :
    let u := rootIndex D t j
    let v := logIndex D t j
    u^D * 2^(v*j) ≤ (grid D)^D ∧ (grid D)^D < u^D * 2^((v+1)*j) := by
  let u := rootIndex D t j
  let v := logIndex D t j
  let P := fun a : ℕ => u^D * 2^(a*j) ≤ grid D^D
  have zero : P 0 := by simpa [P,u] using Nat.pow_le_pow_left (rootIndex_le D t j) D
  refine ⟨Nat.findGreatest_spec (P := P) (Nat.zero_le (5*D)) zero,?_⟩
  by_cases small : v + 1 ≤ 5*D
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self v) small)
  · have le : grid D ≤ 32*u := (root_power hd ht cap).1
    have pos : 0 < u := by unfold grid at le; omega
    have big : 5*D < (v+1)*j := lt_of_lt_of_le (by omega : 5*D < v+1)
      (Nat.le_mul_of_pos_right _ hj)
    apply (Nat.pow_le_pow_left le D).trans_lt
    rw [mul_pow, mul_comm (32^D), show 32^D = 2^(5*D) by rw [pow_mul]; norm_num]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) big) (by positivity)

private lemma exact_power (ht : 0 < t) (hj : 0 < j) (cap : 8*j ≤ 7*t) (D : ℕ) :
    let p := (j:ℝ)/t
    ((grid D:ℝ) * y t j)^D * 2^(tilt p * p * D) = (grid D:ℝ)^D := by
  let p := (j:ℝ)/t
  have hp : 0 < p := by unfold p; positivity
  have yp : 0 < y t j := by linarith [(y_range ht cap).1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eq : (2:ℝ)^(-(tilt p * p)) = y t j := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), tilt, div_mul_cancel₀ _ hp.ne',
      neg_div, neg_neg, mul_div_cancel₀ _ hlog.ne']
    exact Real.exp_log yp
  dsimp only
  rw [mul_pow, ← eq, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc,
    ← mul_pow, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  simp [p]

private lemma exp_le {a b : ℝ} (h : (2:ℝ)^a ≤ 2^b) : a ≤ b := by
  by_contra! bad
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) bad).not_ge h

private lemma log_interval (hd : 0 < D) (ht : 0 < t) (hj : 0 < j) (cap : 8*j ≤ 7*t) :
    let v := logIndex D t j
    let p := (j:ℝ)/t
    let a := tilt p * p * D
    a ≤ (v+1:ℝ)*j ∧ (v:ℝ)*j ≤ a + 1 := by
  let v := logIndex D t j
  let p := (j:ℝ)/t
  let a := tilt p * p * D
  let A := ((grid D:ℝ) * y t j)^D
  let B := (rootIndex D t j:ℝ)^D
  have yz : 0 < y t j := by linarith [(y_range ht cap).1]
  have pos : 0 < A := by unfold A grid; positivity
  obtain ⟨_,lower,upper⟩ := root_power hd ht cap
  obtain ⟨pass,fail⟩ := log_search hd ht hj cap
  have passed : B * (2:ℝ)^(v*j) ≤ (grid D:ℝ)^D := by unfold B; exact_mod_cast pass
  have failed : (grid D:ℝ)^D < B * (2:ℝ)^((v+1)*j) := by unfold B; exact_mod_cast fail
  have eq : A * (2:ℝ)^a = (grid D:ℝ)^D := exact_power ht hj cap D
  constructor
  · apply exp_le
    apply le_of_mul_le_mul_left _ pos
    change A * (2:ℝ)^a ≤ A * 2^(((v:ℝ)+1)*j)
    rw [eq, show ((v:ℝ)+1)*j = (((v+1)*j:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
    exact failed.le.trans (mul_le_mul_of_nonneg_right upper (by positivity))
  · apply exp_le
    apply le_of_mul_le_mul_left _ pos
    change A * (2:ℝ)^((v:ℝ)*j) ≤ A * 2^(a+1)
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, ← mul_assoc, eq,
      ← Nat.cast_mul, Real.rpow_natCast]
    have ab : A ≤ 2*B := by change A/2 ≤ B at lower; linarith
    linarith only [passed,mul_le_mul_of_nonneg_right ab (by positivity : 0 ≤ (2:ℝ)^(v*j))]

lemma supplied_eq (n t j : ℕ) :
    (supplied n t j:ℝ) = (numerator n t j:ℝ) / (2*n) := by
  unfold supplied
  push_cast
  rfl

/-- Uniform, one-sided `1/n` accuracy, including the smallest entry
`j = 1`. The price is a rational with denominator dividing `2n`. -/
theorem supplied_bounds (hn : 0 < n) (ht : 0 < t) (hj : 0 < j) (cap : 8*j ≤ 7*t) :
    tilt ((j:ℝ)/t) ≤ (supplied n t j:ℝ) ∧
    (supplied n t j:ℝ) ≤ tilt ((j:ℝ)/t) + 1/n := by
  have dp : 0 < scale n t := by unfold scale; positivity
  obtain ⟨left,right⟩ := log_interval dp ht hj cap
  let p := (j:ℝ)/t
  have eq : tilt p * p * (scale n t:ℝ) = tilt p * (2*n) * j := by
    unfold scale
    push_cast
    have x : p*t = j := div_mul_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)
    calc
      _ = tilt p * (2*n) * (p*t) := by ring
      _ = _ := by rw [x]
  rw [eq] at left right
  have np : (0:ℝ) < n := by positivity
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have nz : (0:ℝ) < 2*n := by positivity
  rw [supplied_eq, le_div_iff₀ nz, div_le_iff₀ nz, add_mul,
    show 1/(n:ℝ)*(2*n) = 2 by field_simp, numerator, Nat.cast_add, Nat.cast_one]
  constructor
  · exact le_of_mul_le_mul_right left (by positivity : (0:ℝ) < j)
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < j)
    linarith only [right,jp]

/-- The exact grid price from `PhysicalMenu` at resolution `2n` lies
below the computed price. This direction keeps the rejection quota. -/
theorem rounded_le (hn : 0 < n) (ht : 0 < t) (hj : 0 < j) (cap : 8*j ≤ 7*t) :
    rounded (2*n) ((j:ℝ)/t) ≤ (supplied n t j:ℝ) := by
  have lo := (supplied_bounds hn ht hj cap).1
  rw [supplied_eq, le_div_iff₀ (by positivity), mul_comm] at lo
  rw [rounded, supplied_eq, Nat.cast_mul, Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have b : ⌈2 * (n:ℝ) * tilt ((j:ℝ)/t)⌉ ≤ (numerator n t j:ℤ) :=
    Int.ceil_le.mpr (by push_cast; exact lo)
  exact_mod_cast b

variable {J R B : Type} [Fintype J] (rows : R → J → Option Bool) (bin : J → B) {T : ℕ}

/-- Integer version of the cap and threshold check for a fixed tuple.
This also applies to glued rows. No log, cast to real, or division is
needed on the right hand side. -/
theorem integer_wins (v : Fin t → R) (x : Word J) (hn : 0 < n) (ht : 0 < t)
    (a b : ℕ) (hb : 0 < b) (j : ℕ) :
    let e := fun i => (univ.filter fun k => rows (v k) i = some (!x i)).card
    let W := ∑ k, (univ.filter fun i => rows (v k) i ≠ none).card
    wins rows v ((j:ℝ)/t) (supplied n t j) ((a:ℝ)/b) x ↔
      (∀ i, e i ≤ j) ∧
      a*t*(2*n) + b*numerator n t j*(∑ i, e i) ≤ b*(2*n)*W := by
  intro e W
  have tp : (0:ℝ) < t := by positivity
  have np : (0:ℝ) < n := by positivity
  have bp : (0:ℝ) < b := by positivity
  have vote_eq (i) : vote rows v x i = (e i:ℝ)/t := by
    unfold vote error
    rw [bits_sum]
    congr 2
    apply congrArg Finset.card
    ext k
    simp only [mem_filter]
  have wt : weight rows v = (W:ℝ)/t := by simp only [weight,W,Nat.cast_sum]
  unfold wins score
  simp_rw [vote_eq, div_le_div_iff_of_pos_right tp, Nat.cast_le]
  rw [wt, supplied_eq, ← sum_div, ← Nat.cast_sum]
  apply and_congr_right'
  rw [le_sub_iff_add_le]
  have eq : (a:ℝ)/b + (numerator n t j:ℝ)/(2*n) * ((∑ i, e i:ℕ):ℝ)/t =
      ((a:ℝ)*t*(2*n) + b*numerator n t j*((∑ i, e i:ℕ):ℝ)) / ((b:ℝ)*(2*n)*t) := by
    field_simp
  rw [← mul_div_assoc, eq, div_le_div_iff₀ (by positivity) tp,
    ← mul_assoc (W:ℝ), mul_le_mul_iff_left₀ tp, mul_comm (W:ℝ)]
  norm_cast

/-- The same bin and table semantics as `PhysicalMenu.test`, replacing
only the price. -/
def effectiveEntry (n t j : ℕ) (s : ℝ) (x : Word J) : Prop :=
  2 ≤ t ∧ 1 ≤ j ∧ 8*j ≤ 7*t ∧ ∃ v : Fin t → B → Option R,
    wins (glue rows bin) v ((j:ℝ)/t) (supplied n t j) s x

def effectiveTest (n T : ℕ) (s : ℝ) (x : Word J) : Bool :=
  if ∃ k l : Fin T, effectiveEntry rows bin n (k.val+1) (l.val+1) s x then false else true

theorem effective_cover (ht : 2 ≤ t) (htT : t ≤ T) (hj : 1 ≤ j) (hj' : 8*j ≤ 7*t)
    (n : ℕ) (s : ℝ) :
    CoversVote rows (effectiveTest rows bin n T s) t ((j:ℝ)/t) (supplied n t j) s := by
  intro x v cap pay
  unfold effectiveTest
  apply ite_eq_left
  refine ⟨⟨t-1,by omega⟩, ⟨j-1,by omega⟩, ?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel hj]
  exact ⟨ht,hj,hj',fun k _ => some (v k),cap,pay⟩

theorem effective_menu (hn : 0 < n) (T : ℕ) (s : ℝ) :
    Menu rows (effectiveTest rows bin n T s) T (1/n) s := by
  intro t ht htT
  have h := effective_cover rows bin ht htT (j := 1) le_rfl (by omega) n s
  have b := supplied_bounds hn (t := t) (by omega) (j := 1) (by decide) (by omega)
  rw [Nat.cast_one] at h b
  exact ⟨_,b.1,b.2,h⟩

/-- Pointwise domination permits any data-dependent choice of winning
tuples. It does not condition on the result of either optimisation. -/
theorem subtest (hn : 0 < n) (T : ℕ) (s : ℝ) (x : Word J)
    (bad : effectiveTest rows bin n T s x = false) :
    test rows bin (2*n) T s x = false := by
  unfold effectiveTest at bad
  split at bad
  · rename_i h
    obtain ⟨k,l,ht,hj,cap,v,site,bill⟩ := h
    unfold test
    apply ite_eq_left
    refine ⟨k,l,ht,hj,cap,v,site,bill.trans ?_⟩
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_right (rounded_le hn (by omega) hj cap)
    exact sum_nonneg fun i _ => marginal_nonneg _ v i (x i)
  · contradiction

theorem effective_bill [DecidableEq J] [Fintype R] [Fintype B] [DecidableEq B]
    (hn : 0 < n) (T : ℕ) (s : ℝ) :
    density {x | effectiveTest rows bin n T s x = false} ≤ count R B T * 2^(-s) := by
  apply le_trans _ (rejection_bill rows bin (by positivity : 0 < 2*n) T s)
  exact fair_mono fun x => bit_mono (subtest rows bin hn T s x)

theorem effective_reject {h w ε : ℝ} (ht : 2 ≤ T) (hw : 0 < w) (he : ε < 1)
    (heavy : ∀ a, h+w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ))
    (n : ℕ) {x : Word J} (hit : Mandatory rows x) :
    effectiveTest rows bin n T (h+ε*w) x = false := by
  obtain ⟨a,ha⟩ := hit
  apply effective_cover rows bin (t := 2) le_rfl ht (j := 1) le_rfl (by norm_num) n _
    x (fun _ => a)
  · intro i
    simp [vote, error, bit_false (ha i)]
  · simp only [vote, error, fun i => bit_false (ha i), sum_const_zero, zero_div, mul_zero,
      sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith only [heavy a, mul_le_mul_of_nonneg_right he.le hw.le]

open DictionaryQuota in
/-- The dictionary and all parameters are unchanged. The test uses only
the integer searches above to supply its prices. -/
def effectiveRule (U : Machine) (N n : ℕ) (hn : 0 < n) :=
  effectiveTest (terms U N n) (DictionaryQuota.bin N n hn) n (DictionaryQuota.T n)
    (h N n + ε n * w N n)

open DictionaryQuota in
theorem effective_quota {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ L : ℕ, 6 ≤ L → ∀ᶠ n : ℕ in atTop,
      L ≤ n ∧ Range (n^L) n ∧ ∃ hn : 0 < n, ∀ U : Machine,
        let N := n^L
        let f := effectiveRule U N n hn
        let dict := terms U N n
        (∀ x, Mandatory dict x → f x = false) ∧
        density {x | f x = false} ≤ (2:ℝ)^(-(h N n:ℝ) - ε n * w N n / 2) ∧
        DisjointPricing.Budget dict f 0 (w N n) ((supplied n 4 3:ℝ) / (1-ε n)) ∧
        DisjointPricing.Budget dict f M (w N n) (2+δ) := by
  obtain ⟨M,two,bound⟩ := sharp_family hd
  refine ⟨M,two,?_⟩
  intro L hl
  filter_upwards [eventually_room,eventually_ge_atTop L,eventually_ge_atTop M,
    eventually_gt_atTop (2^M : ℕ)] with n room size mn large
  let N := n^L
  have r : Range N n := range_of_power hl (two.trans mn)
  have hn : 0 < n := by omega
  have mq : M ≤ q n := ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr large).le
  have big : 4 ≤ DictionaryQuota.T n ∧ M ≤ DictionaryQuota.T n := by
    unfold DictionaryQuota.T; constructor <;> nlinarith
  refine ⟨size,r,hn,?_⟩
  intro U
  let d := terms U N n
  let b := DictionaryQuota.bin N n hn
  let s : ℝ := h N n + ε n * w N n
  let f := effectiveRule U N n hn
  have pos : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have small : ε n ≤ 1 / M := one_div_le_one_div_of_le pos (by exact_mod_cast mq)
  have slack : ε n < 1 := small.trans_lt ((div_lt_one pos).mpr
    (by exact_mod_cast (by omega : 1 < M)))
  have wp : (0:ℝ) < w N n := Nat.cast_pos.mpr r.positive
  have heavy (a : DictionaryQuota.D U N n) :
      (h N n:ℝ) + w N n ≤ ((univ.filter fun i => d a i ≠ none).card : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (DictionaryQuota.heavy r.strict.le a)
  refine ⟨fun _ => effective_reject d b (by omega) wp slack heavy n, ?_, ?_,
    bound d f (DictionaryQuota.T n) (h N n) (w N n) (ε n) (1/n) big.2 wp small
      (one_div_le_one_div_of_le pos (by exact_mod_cast mn)) heavy (effective_menu d b hn _ s)⟩
  · apply (effective_bill d b hn (DictionaryQuota.T n) s).trans
    apply (mul_le_mul_of_nonneg_right (room L hl U) (by positivity : (0:ℝ) ≤ 2^(-s))).trans_eq
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    change (2:ℝ)^(ε n * w N n / 2 + -s) = 2^(-(h N n:ℝ) - ε n * w N n / 2)
    unfold s
    congr 1
    ring
  · have cover := effective_cover d b (t := 4) (by decide) big.1 (j := 3)
      (by decide) (by decide) n s
    have low := (supplied_bounds hn (t := 4) (by decide) (j := 3) (by decide) (by decide)).1
    norm_num only [Nat.cast_ofNat] at cover low
    have lp := (tilt_nonneg (by norm_num : (0:ℝ) < 3/4) (by norm_num)).trans low
    exact @DisjointPricing.cyclic_family (Fin N) inferInstance f (DictionaryQuota.D U N n)
      d (h N n) (w N n) (ε n) (supplied n 4 3) wp slack lp heavy cover

#check comparison_bounds
#print axioms comparison_bounds
#check numerator_le
#print axioms numerator_le
#check supplied_bounds
#print axioms supplied_bounds
#check rounded_le
#print axioms rounded_le
#check integer_wins
#print axioms integer_wins
#check effective_menu
#print axioms effective_menu
#check effective_quota
#print axioms effective_quota

end

end GeodesicConsensus.EffectivePrice
