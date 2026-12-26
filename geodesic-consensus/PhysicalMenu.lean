module

public import DisjointPricing
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace GeodesicConsensus.PhysicalMenu
open Finset CyclicPricing DisjointPricing
open scoped Classical
noncomputable section

variable {p c a b : ℝ}

/-- Endpoint of the one-sided test, in unnormalised fair mass. -/
theorem tilt_endpoint (hp : 0 < p) (hu : p < 1) :
    (2:ℝ)^p + 2^(p - tilt p * p) = 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 0 < (2:ℝ)^(1-p) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
  have eq : (2:ℝ)^(-(tilt p * p)) = 2^(1-p) - 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), tilt, div_mul_cancel₀ _ hp.ne',
      neg_div, neg_neg, mul_div_cancel₀ _ hlog.ne', Real.exp_log h]
  rw [sub_eq_add_neg p, Real.rpow_add (by norm_num : (0:ℝ) < 2), eq, mul_sub, mul_one,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_sub_cancel,
    show p + (1 - p) = 1 by ring, Real.rpow_one]

/-- The endpoint identity and the two tangent inequalities at zero already
give the lower bound on the price needed to cancel opposite pins. -/
theorem two_le_tilt (hp : 0 < p) (hu : p < 1) : 2 ≤ tilt p := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e := tilt_endpoint hp hu
  simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at e
  apply le_of_mul_le_mul_right _ (mul_pos hlog hp)
  linarith only [e, Real.add_one_le_exp (Real.log 2 * p),
    Real.add_one_le_exp (Real.log 2 * (p - tilt p * p))]

private lemma chord (x u : ℝ) (h : 0 ≤ u) (hu : u ≤ 1) :
    (2:ℝ)^(u*x) ≤ (1-u) + u * 2^x := by
  simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  let z := Real.log 2 * (u*x)
  have tangent (y : ℝ) : Real.exp z * (y-z+1) ≤ Real.exp y := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-z)) (Real.exp_pos z).le).trans_eq
    rw [← Real.exp_add, add_sub_cancel]
  have l := mul_le_mul_of_nonneg_left (tangent 0) (sub_nonneg.mpr hu)
  have r := mul_le_mul_of_nonneg_left (tangent (Real.log 2 * x)) h
  rw [Real.exp_zero] at l
  unfold z at l r
  linarith only [l,r]

private lemma one_sign (hp : 0 < p) (hu : p < 1) (hc : tilt p ≤ c)
    (ha : 0 ≤ a) (h : a ≤ p) : (2:ℝ)^a + 2^(a-c*a) ≤ 2 := by
  let u := a / p
  have low : 0 ≤ u := div_nonneg ha hp.le
  have up : u ≤ 1 := (div_le_one hp).mpr h
  have eq : u*p = a := div_mul_cancel₀ a hp.ne'
  have left := chord p u low up
  have right := chord (p - tilt p * p) u low up
  rw [eq] at left
  rw [show u * (p - tilt p * p) = a - tilt p * a by
    rw [mul_sub, eq, mul_left_comm, eq]] at right
  have down := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hc ha) a)
  linarith only [left,right,down,congrArg (u * ·) (tilt_endpoint hp hu)]

private lemma two_signs (hp : 0 < p) (hu : p < 1) (hc : tilt p ≤ c)
    (hb : 0 ≤ b) (ba : b ≤ a) (h : a ≤ p) :
    (2:ℝ)^(a+b-c*a) + 2^(a+b-c*b) ≤ 2 := by
  have low := mul_le_mul_of_nonneg_right ((two_le_tilt hp hu).trans hc) hb
  have mono {s u : ℝ} (le : s ≤ u) := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) le
  rw [add_comm]
  exact (add_le_add (mono (show a+b-c*b ≤ a-b by linarith only [low]))
    (mono (show a+b-c*a ≤ a-b-c*(a-b) by linarith only [low]))).trans
    (one_sign hp hu hc (sub_nonneg.mpr ba) (by linarith))

private def factor (p c mass q : ℝ) : ℝ := if q ≤ p then 2^(mass - c*q) else 0

private lemma factor_nonneg (p c mass q : ℝ) : 0 ≤ factor p c mass q := by
  unfold factor; split <;> positivity

/-- Fair single-site price: either, both, or neither bit may pass. -/
private lemma local_bill (hp : 0 < p) (hu : p < 1) (hc : tilt p ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
    factor p c (a+b) a + factor p c (a+b) b ≤ 2 := by
  have lone (q : ℝ) (hq : 0 ≤ q) : (2:ℝ)^(a+b-c*q) ≤ 2 := by
    have cp := (tilt_nonneg hp hu).trans hc
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      ((sub_le_self _ (mul_nonneg cp hq)).trans h)).trans_eq (Real.rpow_one _)
  unfold factor
  split_ifs with h₁ h₂
  · rcases le_total b a with ba | ab
    · exact two_signs hp hu hc hb ba h₁
    · rw [add_comm a b, add_comm]
      exact two_signs hp hu hc ha ab h₂
  · simpa using lone a ha
  · simpa using lone b hb
  · norm_num

variable {R J B : Type} {t T n : ℕ} (rows : R → J → Option Bool)

/-- Fraction of the tuple that conflicts with bit `z` at site `i`. -/
def marginal (v : Fin t → R) (i : J) (z : Bool) : ℝ :=
  (∑ k, bit (rows (v k) i = some (!z))) / t

lemma marginal_vote (v : Fin t → R) (x : Word J) (i : J) :
    marginal rows v i (x i) = vote rows v x i := rfl

lemma marginal_nonneg (v : Fin t → R) (i : J) (z : Bool) :
    0 ≤ marginal rows v i z := by
  exact div_nonneg (sum_nonneg fun _ _ => by unfold bit; split <;> norm_num) (Nat.cast_nonneg _)

def mass (v : Fin t → R) (i : J) := marginal rows v i true + marginal rows v i false

theorem mass_eq (v : Fin t → R) (i : J) :
    mass rows v i = (∑ k, bit (rows (v k) i ≠ none)) / t := by
  unfold mass marginal
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  cases rows (v k) i with
  | none => simp [bit]
  | some z => cases z <;> simp [bit]

lemma mass_le_one (v : Fin t → R) (i : J) : mass rows v i ≤ 1 := by
  rw [mass_eq, bits_sum]
  rcases t.eq_zero_or_pos with rfl | ht
  · simp
  · apply (div_le_one (by positivity : (0:ℝ) < t)).mpr
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin t)

variable [Fintype J]

def weight (v : Fin t → R) :=
  (∑ k, ((univ.filter fun j => rows (v k) j ≠ none).card : ℝ)) / t

theorem sum_mass (v : Fin t → R) : ∑ i, mass rows v i = weight rows v := by
  simp_rw [mass_eq]
  rw [← sum_div, sum_comm]
  simp only [bits_sum, weight]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 2
  ext i
  simp only [mem_filter]

def score (v : Fin t → R) (x : Word J) (c : ℝ) :=
  weight rows v - c * ∑ i, vote rows v x i

lemma score_eq (v : Fin t → R) (x : Word J) (c : ℝ) :
    score rows v x c = ∑ i, (mass rows v i - c * marginal rows v i (x i)) := by
  rw [sum_sub_distrib, sum_mass, ← mul_sum]; rfl

variable [DecidableEq J]

/-- The tuple is fixed before the fair draw. Pins may overlap arbitrarily,
and equal rows need not be merged. -/
theorem joint_moment (v : Fin t → R) (hp : 0 < p) (hu : p < 1) (hc : tilt p ≤ c) :
    fair (fun x => bit (∀ i, vote rows v x i ≤ p) * 2^(score rows v x c)) ≤ 1 := by
  let g := fun i z => factor p c (mass rows v i) (marginal rows v i z)
  have prod (x : Word J) : bit (∀ i, vote rows v x i ≤ p) * (2:ℝ)^(score rows v x c) =
      ∏ i, g i (x i) := by
    by_cases pass : ∀ i, vote rows v x i ≤ p
    · rw [bit_true pass, one_mul, score_eq, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
      exact prod_congr rfl fun i _ =>
        (ite_eq_left (show marginal rows v i (x i) ≤ p from pass i)).symm
    · rw [bit_false pass, zero_mul]
      push Not at pass
      obtain ⟨i,hi⟩ := pass
      exact (prod_eq_zero (mem_univ i) (ite_eq_right (not_le.mpr hi) : g i (x i) = 0)).symm
  have single (i : J) : ∑ z, g i z ≤ 2 := by
    simpa only [Fintype.sum_bool, g, mass] using local_bill hp hu hc
      (marginal_nonneg rows v i true) (marginal_nonneg rows v i false) (mass_le_one rows v i)
  have bound (s : Finset J) : (∏ i ∈ s, ∑ z, g i z) ≤ 2^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
      exact mul_le_mul (single i) ih
        (prod_nonneg fun _ _ => sum_nonneg fun _ _ => factor_nonneg ..) (by norm_num)
  unfold fair
  simp_rw [prod]
  rw [← Fintype.prod_sum g]
  apply (mul_le_mul_of_nonneg_left (bound univ) (by positivity : (0:ℝ) ≤ (1/2)^Fintype.card J)).trans_eq
  rw [card_univ, ← mul_pow]; norm_num

def wins (v : Fin t → R) (p c threshold : ℝ) (x : Word J) : Prop :=
  (∀ i, vote rows v x i ≤ p) ∧ threshold ≤ score rows v x c

theorem tuple_quota (v : Fin t → R) (hp : 0 < p) (hu : p < 1) (hc : tilt p ≤ c)
    (s : ℝ) : density {x | wins rows v p c s x} ≤ (2:ℝ)^(-s) := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div, le_div_iff₀ (by positivity)]
  unfold density
  rw [show ∀ g : Word J → ℝ, fair g * (2:ℝ)^s = fair (fun x => g x * 2^s) by
    intro g; unfold fair; rw [mul_assoc, sum_mul]]
  apply le_trans _ (joint_moment rows v hp hu hc)
  refine fair_mono fun x => ?_
  change bit (wins rows v p c s x) * _ ≤ _
  by_cases ok : wins rows v p c s x
  · rw [bit_true ok, bit_true ok.1, one_mul, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ok.2
  · rw [bit_false ok, zero_mul]
    unfold bit; split <;> positivity

/-- A rational grid, with no need for the chart to choose the price. -/
def rounded (n : ℕ) (p : ℝ) : ℝ := (⌈(n:ℝ) * tilt p⌉ : ℝ) / n

theorem rounded_bounds (hn : 0 < n) (p : ℝ) :
    tilt p ≤ rounded n p ∧ rounded n p ≤ tilt p + 1/n := by
  have pos : (0:ℝ) < n := by positivity
  unfold rounded
  rw [le_div_iff₀ pos, div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne', mul_comm (tilt p)]
  exact ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le⟩

/-- A bin chooses an actual dictionary entry or the blank projection.
Each assembled row uses the indicated projection at every physical site. -/
def blank (a : Option R) (i : J) : Option Bool := a.bind fun r => rows r i

variable (bin : J → B)

def glue (a : B → Option R) (i : J) := blank rows (a (bin i)) i

/-- One table entry. `v` can use unrelated dictionary entries in different
bins; a glued row need not itself be a dictionary entry. -/
def entry (n t j : ℕ) (s : ℝ) (x : Word J) : Prop :=
  2 ≤ t ∧ 1 ≤ j ∧ 8*j ≤ 7*t ∧ ∃ v : Fin t → B → Option R,
    wins (glue rows bin) v ((j:ℝ)/t) (rounded n ((j:ℝ)/t)) s x

/-- `false` is rejection. Both indices range from one to `T`, inclusive. -/
def test (n T : ℕ) (s : ℝ) (x : Word J) : Bool :=
  if ∃ k l : Fin T, entry rows bin n (k.val+1) (l.val+1) s x then false else true

omit [DecidableEq J] in
theorem global_cover {j : ℕ} (ht : 2 ≤ t) (htT : t ≤ T) (hj : 1 ≤ j) (hj' : 8*j ≤ 7*t)
    (n : ℕ) (s : ℝ) :
    CoversVote rows (test rows bin n T s) t ((j:ℝ)/t) (rounded n ((j:ℝ)/t)) s := by
  intro x v cap pay
  unfold test
  apply ite_eq_left
  refine ⟨⟨t-1,by omega⟩, ⟨j-1,by omega⟩, ?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel hj]
  exact ⟨ht,hj,hj',fun k _ => some (v k),cap,pay⟩

omit [DecidableEq J] in
theorem physical_menu (hn : 0 < n) (T : ℕ) (s : ℝ) :
    Menu rows (test rows bin n T s) T (1/n) s := by
  intro t ht htT
  have h := global_cover rows bin ht htT (j := 1) le_rfl (by omega) n s
  rw [Nat.cast_one] at h
  exact ⟨_, (rounded_bounds hn _).1, (rounded_bounds hn _).2, h⟩

omit [DecidableEq J] in
theorem mandatory_rejected {h w ε : ℝ} (ht : 2 ≤ T) (hw : 0 ≤ w) (he : ε ≤ 1)
    (heavy : ∀ a, h+w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ))
    (n : ℕ) {x : Word J} (hit : Mandatory rows x) :
    test rows bin n T (h+ε*w) x = false := by
  obtain ⟨a,ha⟩ := hit
  apply global_cover rows bin (t := 2) le_rfl ht (j := 1) le_rfl (by norm_num) n _
    x (fun _ => a)
  · intro i
    simp [vote, error, bit_false (ha i)]
  · simp only [vote, error, fun i => bit_false (ha i), sum_const_zero, zero_div, mul_zero,
      sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith only [heavy a, mul_le_mul_of_nonneg_right he hw]

omit [DecidableEq J] in
/-- For each bin the maximisation sees only its local word. Summing the
winning local scores gives the actual global score, not a separate lower
weight guarantee in each bin. -/
theorem glued_wins_iff [Fintype B] [DecidableEq B] (v : Fin t → B → Option R)
    (x : Word J) (p c s : ℝ) :
    wins (glue rows bin) v p c s x ↔
      (∀ b, ∀ i, bin i = b → vote (blank rows) (fun k => v k b) x i ≤ p) ∧
      s ≤ ∑ b, ∑ i with bin i = b,
        (mass (blank rows) (fun k => v k b) i - c * vote (blank rows) (fun k => v k b) x i) := by
  unfold wins
  rw [score_eq, ← sum_fiberwise univ bin]
  have eq : (∑ b, ∑ i with bin i = b, (mass (glue rows bin) v i -
      c * marginal (glue rows bin) v i (x i))) =
      ∑ b, ∑ i with bin i = b,
        (mass (blank rows) (fun k => v k b) i - c * vote (blank rows) (fun k => v k b) x i) := by
    refine sum_congr rfl fun b _ => sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.mp hi).2]
    rfl
  rw [eq]
  exact and_congr_left' ⟨fun h b i e => e ▸ h i, fun h i => h (bin i) i rfl⟩

private lemma union_bill {K : Type} [Fintype K] (P : Word J → Prop)
    (F : K → Word J → Prop) (b : ℝ) (sub : ∀ x, P x → ∃ k, F k x)
    (one : ∀ k, density {x | F k x} ≤ b) :
    density {x | P x} ≤ Fintype.card K * b := by
  calc
    _ ≤ fair (fun x => ∑ k, bit (F k x)) := by
      apply fair_mono
      intro x
      have pos (k) (_ : k ∈ (univ : Finset K)) : 0 ≤ bit (F k x) := by
        unfold bit; split <;> norm_num
      change bit (P x) ≤ _
      by_cases hx : P x
      · obtain ⟨k,hk⟩ := sub x hx
        exact (bit_mono (fun _ => hk)).trans (single_le_sum pos (mem_univ k))
      · rw [bit_false hx]; exact sum_nonneg pos
    _ = ∑ k, density {x | F k x} := (fair_sum univ (fun k x => bit (F k x))).symm
    _ ≤ _ := by simpa using sum_le_sum (s := univ) fun k _ => one k

variable [Fintype R] [Fintype B] [DecidableEq B]

def allowed (x : Word J) (t : ℕ) (p : ℝ) (b : B) : Finset (Fin t → Option R) :=
  univ.filter fun v => ∀ i, bin i = b → vote (blank rows) v x i ≤ p

def localScore (x : Word J) (c : ℝ) (b : B) (v : Fin t → Option R) : ℝ :=
  ∑ i with bin i = b, (mass (blank rows) v i - c * vote (blank rows) v x i)

omit [DecidableEq J] [Fintype B] in
lemma allowed_nonempty (x : Word J) (t : ℕ) (hp : 0 ≤ p) (b : B) :
    (allowed rows bin x t p b).Nonempty := by
  refine ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _, fun i _ => ?_⟩⟩
  simpa [vote, error, blank, bit] using hp

def optimum (x : Word J) (t : ℕ) (hp : 0 ≤ p) (c : ℝ) (b : B) : ℝ :=
  (allowed rows bin x t p b).sup' (allowed_nonempty rows bin x t hp b) (localScore rows bin x c b)

omit [DecidableEq J] in
/-- Binwise maximisation is exact, with a common cap and price. The
maximising rows are chosen *after* seeing the word, not fixed in the
moment inequality. -/
theorem optimum_iff (x : Word J) (t : ℕ) (hp : 0 ≤ p) (c s : ℝ) :
    (∃ v : Fin t → B → Option R, wins (glue rows bin) v p c s x) ↔
      s ≤ ∑ b, optimum rows bin x t hp c b := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨cap,bill⟩ := (glued_wins_iff rows bin v x p c s).mp hv
    refine bill.trans (sum_le_sum fun b _ => ?_)
    have mem : (fun k => v k b) ∈ allowed rows bin x t p b :=
      mem_filter.mpr ⟨mem_univ _, cap b⟩
    exact le_sup' (localScore rows bin x c b) mem
  · intro h
    choose u mem eq using fun b => exists_mem_eq_sup' (allowed_nonempty rows bin x t hp b)
      (localScore rows bin x c b)
    refine ⟨fun k b => u b k, (glued_wins_iff rows bin _ _ _ _ _).mpr ⟨?_, h.trans_eq ?_⟩⟩
    · intro b
      have hb := mem b
      unfold allowed at hb
      exact (mem_filter.mp hb).2
    · exact sum_congr rfl fun b _ => eq b

private theorem entry_bill (hn : 0 < n) (ht : t ≤ T) (j : ℕ) (s : ℝ) :
    density {x | entry rows bin n t j s x} ≤
      (((Fintype.card R:ℝ)+1)^Fintype.card B)^T * 2^(-s) := by
  by_cases valid : 2 ≤ t ∧ 1 ≤ j ∧ 8*j ≤ 7*t
  · let q := (j:ℝ)/t
    have tp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hp : 0 < q := div_pos (by exact_mod_cast (by omega : 0 < j)) tp
    have hu : q < 1 := (div_lt_one tp).mpr (by exact_mod_cast (by omega : j < t))
    apply (union_bill (entry rows bin n t j s) (fun v : Fin t → B → Option R =>
      wins (glue rows bin) v q (rounded n q) s) (2^(-s)) (fun _ h => h.2.2.2)
      (fun v => tuple_quota _ v hp hu (rounded_bounds hn _).1 s)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_right₀ (one_le_pow₀ (by simp)) ht
  · have no (x) : ¬ entry rows bin n t j s x := fun h => valid ⟨h.1,h.2.1,h.2.2.1⟩
    change fair (fun x => bit (entry rows bin n t j s x)) ≤ _
    simp_rw [fun x => bit_false (no x), fair_const]
    positivity

/-- All indices and projection choices are charged, *before* any
maximisation or chart selection. -/
def count (R B : Type) [Fintype R] [Fintype B] (T : ℕ) : ℝ :=
  T * ((T:ℝ) * (((Fintype.card R:ℝ)+1)^Fintype.card B)^T)

theorem rejection_bill (hn : 0 < n) (T : ℕ) (s : ℝ) :
    density {x | test rows bin n T s x = false} ≤ count R B T * 2^(-s) := by
  let C := (((Fintype.card R:ℝ)+1)^Fintype.card B)^T * 2^(-s)
  let E := fun k l : Fin T => entry rows bin n (k.val+1) (l.val+1) s
  have one (k : Fin T) : density {x | ∃ l : Fin T, E k l x} ≤ (T:ℝ) * C := by
    simpa only [Fintype.card_fin] using union_bill (fun x => ∃ l, E k l x) (E k) C
      (fun _ h => h) (fun l => entry_bill rows bin hn k.isLt (l.val+1) s)
  have sub (x) (h : test rows bin n T s x = false) : ∃ k : Fin T, ∃ l : Fin T, E k l x := by
    simpa only [test, ite_eq_left_iff, Bool.true_eq_false, imp_false, not_not] using h
  apply (union_bill _ (fun k x => ∃ l, E k l x) _ sub one).trans_eq
  rw [Fintype.card_fin, count]
  unfold C
  ring

/-- Finite fair quota, including blank projections and every `j/t` in
the menu; the room comparison uses just dictionary and bin sizes. -/
theorem quota (hn : 0 < n) {h slack : ℝ} (room : count R B T ≤ 2^slack) :
    density {x | test rows bin n T (h+slack) x = false} ≤ (2:ℝ)^(-h) := by
  apply (rejection_bill rows bin hn T _).trans
  apply (mul_le_mul_of_nonneg_right room (by positivity : (0:ℝ) ≤ 2^(-(h+slack)))).trans_eq
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), show slack + -(h+slack) = -h by ring]

omit [DecidableEq B] in
/-- Translating a dictionary encoding bound to the finite room comparison. -/
theorem count_le {A D slack : ℝ} (dict : (Fintype.card R:ℝ) + 1 ≤ 2^A)
    (tags : (T:ℝ)^2 ≤ 2^D) (room : D + A * Fintype.card B * T ≤ slack) :
    count R B T ≤ 2^slack := by
  rw [count, ← mul_assoc, ← sq]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) room)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul tags (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) dict _) _) (by positivity) (by positivity)

omit [DecidableEq J] [DecidableEq B] [Fintype B] [Fintype R] in
theorem cyclic_physical_family {h w ε : ℝ} (hn : 0 < n) (ht : 4 ≤ T) (hw : 0 < w)
    (he : ε < 1) (heavy : ∀ a, h+w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ)) :
    DisjointPricing.Budget rows (test rows bin n T (h+ε*w)) 0 w (rounded n (3/4) / (1-ε)) := by
  have hcover := global_cover rows bin (t := 4) (by norm_num) ht (j := 3) (by norm_num)
    (by norm_num) n (h+ε*w)
  norm_num only [Nat.cast_ofNat] at hcover
  have lp := (tilt_nonneg (by norm_num : (0:ℝ) < 3/4) (by norm_num)).trans
    (rounded_bounds hn _).1
  refine @DisjointPricing.cyclic_family J inferInstance (test rows bin n T (h+ε*w)) R
    rows h w ε (rounded n (3/4)) hw he lp heavy ?_
  exact hcover

/-- A single concrete test with the sharp family budget and no menu
hypothesis. The dimension cutoff precedes all dictionary and bin choices. -/
theorem sharp_physical_family {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ {J R B : Type} [Fintype J] [DecidableEq J] [Fintype R]
      [Fintype B] [DecidableEq B] (rows : R → J → Option Bool) (bin : J → B)
      (n T : ℕ) (h w ε : ℝ), M ≤ n → M ≤ T → 0 < w → ε ≤ 1 / M →
      (∀ a, h+w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ)) →
      count R B T ≤ 2^(ε*w) →
      let f := test rows bin n T (h+ε*w)
      (∀ x, Mandatory rows x → f x = false) ∧ density {x | f x = false} ≤ (2:ℝ)^(-h) ∧
      DisjointPricing.Budget rows f M w (2+δ) := by
  obtain ⟨M,two,bound⟩ := sharp_family hd
  refine ⟨M,two,?_⟩
  intro J R B _ _ _ _ _ rows bin n T h w ε hn ht hw he heavy room
  have np : 0 < n := by omega
  have mp : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have small := he.trans ((div_le_one mp).mpr (by exact_mod_cast (by omega : 1 ≤ M)))
  exact ⟨fun _ => mandatory_rejected rows bin (two.trans ht) hw.le small heavy n,
    quota rows bin np room, bound rows _ T h w ε (1/n) ht hw he
      (one_div_le_one_div_of_le mp (by exact_mod_cast hn)) heavy (physical_menu rows bin np T _)⟩

#check optimum_iff
#print axioms optimum_iff
#check joint_moment
#print axioms joint_moment
#check physical_menu
#print axioms physical_menu
#check glued_wins_iff
#print axioms glued_wins_iff
#check quota
#print axioms quota
#print axioms count_le
#print axioms cyclic_physical_family
#check sharp_physical_family
#print axioms sharp_physical_family

end
end GeodesicConsensus.PhysicalMenu
