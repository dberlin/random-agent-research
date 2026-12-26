module

public import PhysicalMenu
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace GeodesicConsensus.DictionaryQuota
open Finset Filter PhysicalMenu CyclicPricing
open scoped Classical
noncomputable section

variable {n N m f g L : ℕ}

/-- The decoded full output of a halting program, not a random-access bit
oracle. An invalid encoding or a nonhalting program gives `none`. -/
structure Output where
  time : ℕ
  len : ℕ
  pins : Fin len → ℕ × Bool

/-- The same machine is used at all word sizes and cutoffs. No efficiency
or universality assumption is needed for the finite counting bound. -/
abbrev Machine := (j : ℕ) → (Fin j → Bool) → Option Output
abbrev Row (N : ℕ) := Fin N → Option Bool
abbrev Program (n : ℕ) := Σ j : Fin (n+1), Fin j.val → Bool

def pins (P : Row N) := (univ.filter fun i => P i ≠ none).card

def Prints (U : Machine) (f : ℕ) (u : Program n) (P : Row N) : Prop :=
  ∃ o, U u.1.val u.2 = some o ∧ 1 ≤ o.time ∧ u.1.val + Nat.clog 2 o.time ≤ n ∧
    o.len = f ∧ Function.Injective (fun a => (o.pins a).1) ∧
    (∀ a, (o.pins a).1 < N) ∧
    ∀ i z, P i = some z ↔ ∃ a, o.pins a = (i.val,z)

/-- Equivalence to simulating length `j` up to the actual Kt deadline. -/
theorem deadline (j : Fin (n+1)) (time : ℕ) :
    j.val + Nat.clog 2 time ≤ n ↔ time ≤ 2^(n-j.val) := by
  rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  omega

variable {U : Machine} {u : Program n} {P Q : Row N}

lemma Prints.unique (h : Prints U f u P) (k : Prints U f u Q) : P = Q := by
  obtain ⟨o,ho,_,_,_,_,_,hp⟩ := h
  obtain ⟨o',ho',_,_,_,_,_,hq⟩ := k
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  exact funext fun i => Option.ext fun z => (hp i z).trans (hq i z).symm

lemma Prints.weight (h : Prints U f u P) : pins P = f := by
  obtain ⟨o,_,_,_,len,inj,bound,hp⟩ := h
  let pos := fun a => (⟨(o.pins a).1,bound a⟩ : Fin N)
  have mono : Function.Injective pos := fun _ _ e => inj (congrArg Fin.val e)
  have eq : (univ.filter fun i => P i ≠ none) = univ.image pos := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi
      obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
      obtain ⟨a,ha⟩ := (hp i z).mp hz
      exact ⟨a, Fin.ext (congrArg Prod.fst ha)⟩
    · rintro ⟨a,rfl⟩
      rw [(hp _ (o.pins a).2).mpr ⟨a,rfl⟩]
      simp
  rw [pins, eq, card_image_of_injective _ mono, card_univ, Fintype.card_fin, len]

/-- All pairs in the ordered list may infer. The cut is before entry
`cut`: on the left the later pin is nearer; on the right the earlier.
Opposite straddling pins contribute nothing. -/
def infers {l : ℕ} (V : Fin l → Row N) (cut : ℕ) (i : Fin N) (z : Bool) : Prop :=
  ∃ a b : Fin l, a < b ∧
    ((a.val < cut ∧ cut ≤ b.val ∧ V a i = some z ∧ V b i = some z) ∨
     (b.val < cut ∧ V a i = some (!z) ∧ V b i = some z) ∨
     (cut ≤ a.val ∧ V a i = some z ∧ V b i = some (!z)))

def Original (U : Machine) (n f : ℕ) (P : Row N) := ∃ u : Program n, Prints U f u P

/-- Equality in both directions forces all inferred pins, excludes
conflicts, and permits no extra pins. There is no path filter. -/
def Member (U : Machine) (n f g m : ℕ) (P : Row N) : Prop :=
  Original U n f P ∨ ∃ l ≤ m, ∃ cut ≤ l, ∃ V : Fin l → Row N,
    (∀ a, Original U n f (V a)) ∧ g ≤ pins P ∧
    ∀ i z, P i = some z ↔ infers V cut i z

abbrev Dictionary (U : Machine) (N n f g m : ℕ) := {P : Row N // Member U n f g m P}

def rows (U : Machine) (N n f g m : ℕ) (r : Dictionary U N n f g m) : Row N := r.val

lemma heavy (fg : g ≤ f) (r : Dictionary U N n f g m) :
    g ≤ pins (rows U N n f g m r) := by
  rcases r.property with ⟨u,h⟩ | ⟨_,_,_,_,_,_,h,_⟩
  · exact fg.trans_eq h.weight.symm
  · exact h

private abbrev Code (n m : ℕ) :=
  Program n ⊕ (Fin (m+1) × Fin (m+1) × (Fin m → Program n))

private def represents (U : Machine) (f : ℕ) (P : Row N) : Code n m → Prop
  | .inl u => Prints U f u P
  | .inr (l,c,tape) => ∃ V : Fin l.val → Row N,
    (∀ a, Prints U f (tape (a.castLE (Nat.le_of_lt_succ l.isLt))) (V a)) ∧
    ∀ i z, P i = some z ↔ infers V c.val i z

private lemma represent (r : Dictionary U N n f g m) :
    ∃ d : Code n m, represents U f r.val d := by
  rcases r.property with ⟨u,h⟩ | ⟨l,hl,c,hc,V,orig,_,eq⟩
  · exact ⟨.inl u,h⟩
  · choose u hu using orig
    let tape : Fin m → Program n := fun a =>
      if h : a.val < l then u ⟨a.val,h⟩ else ⟨⟨0,by omega⟩,fun _ => false⟩
    refine ⟨.inr (⟨l,by omega⟩,⟨c,by omega⟩,tape),V,?_,eq⟩
    intro a
    simpa only [tape, Fin.val_castLE, dite_eq_left a.isLt] using hu a

private lemma represented_unique {d : Code n m} (h : represents U f P d)
    (k : represents U f Q d) : P = Q := by
  rcases d with u | ⟨l,c,tape⟩
  · exact Prints.unique h k
  · obtain ⟨V,hv,hp⟩ := h
    obtain ⟨W,hw,hq⟩ := k
    have eq : V = W := funext fun a => (hv a).unique (hw a)
    subst W
    exact funext fun i => Option.ext fun z => (hp i z).trans (hq i z).symm

private lemma program_card (n : ℕ) : Fintype.card (Program n) ≤ 2^(2*n) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (n+1), 2^n := sum_le_sum fun j _ =>
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)
    _ = (n+1) * 2^n := by simp
    _ ≤ 2^n * 2^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = _ := by rw [← pow_add, two_mul]

/-- Two bounded counters (length and cut), a padded tape, and room for
both original entries and the blank bin symbol. -/
theorem dictionary_card (U : Machine) (N n f g m : ℕ) :
    Fintype.card (Dictionary U N n f g m) + 1 ≤ 2^((2*n+2)*(m+1)) := by
  choose enc he using fun r : Dictionary U N n f g m => represent r
  have inj : Function.Injective enc := by
    intro r s e
    have h := he r
    rw [e] at h
    exact Subtype.ext (represented_unique h (he s))
  have bound := Fintype.card_le_of_injective enc inj
  simp only [Code, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at bound
  let a := 2*n*(m+1) + 2*m
  have orig : Fintype.card (Program n) ≤ 2^a :=
    (program_card n).trans (Nat.pow_le_pow_right (by decide) (by unfold a; nlinarith))
  have tape : (m+1) * ((m+1) * Fintype.card (Program n)^m) ≤ 2^a := by
    apply (Nat.mul_le_mul (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
      (Nat.mul_le_mul (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left (program_card n) m))).trans
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; nlinarith)
  rw [show (2*n+2)*(m+1) = a + 2 by unfold a; ring, pow_add]
  have pos : 0 < 2^a := by positivity
  omega

/-! Physical parameters. Natural division in `h` and `f` is exact on
the stated range; `w`, `k`, `bins` are ceilings, `limit` is a floor. -/

def h (N n : ℕ) := N / n
def fSize (N n : ℕ) := h N n + 2 * (N / n^3)
def w (N n : ℕ) := ⌈(N:ℝ) / (n:ℝ)^((13:ℝ)/4)⌉₊
def gSize (N n : ℕ) := h N n + w N n
def k (N n : ℕ) := 1 + ⌈(N:ℝ) / ((fSize N n - gSize N n : ℕ) : ℝ)⌉₊
def limit (N n : ℕ) := ⌊100 * Real.sqrt (k N n)⌋₊
def q (n : ℕ) := Nat.clog 2 n
def T (n : ℕ) := 8 * (q n)^2
def ε (n : ℕ) := 1 / (q n : ℝ)
def bins (N n : ℕ) := ⌈(N:ℝ) / (n:ℝ)^8⌉₊

def bin (N n : ℕ) (hn : 0 < n) (i : Fin N) : Fin (bins N n) :=
  ⟨i.val / n^8, by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < n^8)).mpr
    apply i.isLt.trans_le
    have he := (div_le_iff₀ (by positivity : (0:ℝ) < n^8)).mp
      (Nat.le_ceil ((N:ℝ) / (n:ℝ)^8))
    change (N:ℝ) ≤ (bins N n:ℝ) * (n:ℝ)^8 at he
    exact_mod_cast he⟩

lemma bin_size (hn : 0 < n) (b : Fin (bins N n)) :
    (univ.filter fun i => bin N n hn i = b).card ≤ n^8 := by
  let r := fun i : Fin N => i.val % n^8
  have inj : Set.InjOn r ↑(univ.filter fun i => bin N n hn i = b) := by
    intro i hi j hj eq
    have same : i.val / n^8 = j.val / n^8 :=
      congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    apply Fin.ext
    have h := Nat.mod_add_div i.val (n^8)
    rw [same, show i.val % n^8 = j.val % n^8 from eq, Nat.mod_add_div] at h
    exact h.symm
  rw [← card_image_of_injOn inj]
  apply le_trans _ (card_range (n^8)).le
  exact card_le_card (image_subset_iff.mpr fun i _ =>
    mem_range.mpr (Nat.mod_lt _ (by positivity)))

/-- Finite conditions including nontruncation of the gap. -/
structure Range (N n : ℕ) : Prop where
  large : 2 ≤ n
  size : n^6 ≤ N
  exactH : n * h N n = N
  exactE : n^3 * (N / n^3) = N
  fits : fSize N n ≤ N
  positive : 0 < w N n
  gap : N / n^3 ≤ fSize N n - gSize N n
  strict : gSize N n < fSize N n
  visits : 2 ≤ k N n ∧ k N n ≤ 1 + n^3

theorem range_of_power (hl : 6 ≤ L) (hn : 2 ≤ n) : Range (n^L) n := by
  let N := n^L
  let e := N / n^3
  have np : 0 < n := by omega
  have pos : 0 < N := by unfold N; positivity
  have ne : n^3 * e = N := Nat.mul_div_cancel' (pow_dvd_pow _ (by omega : 3 ≤ L))
  have nh : n * h N n = N := Nat.mul_div_cancel' (dvd_pow_self n (by omega))
  have ep : 0 < e := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, mul_zero] at ne
    omega
  have hEq : h N n = n^2 * e := by
    apply Nat.eq_of_mul_eq_mul_left np
    rw [nh, ← mul_assoc, ← pow_succ', ne]
  have wp : 0 < w N n := Nat.ceil_pos.mpr (by positivity)
  have small : w N n ≤ e := by
    apply Nat.ceil_le.mpr
    have pow : (n:ℝ)^3 ≤ (n:ℝ)^((13:ℝ)/4) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^((13:ℝ)/4))).mpr
    rw [← ne, Nat.cast_mul, Nat.cast_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg _)
  have gap : e ≤ fSize N n - gSize N n := by
    unfold fSize gSize; change e ≤ h N n + 2*e - (h N n + w N n); omega
  have strict : gSize N n < fSize N n := by omega
  have fits : fSize N n ≤ N := by
    have le : 2*e ≤ h N n := hEq.symm ▸ Nat.mul_le_mul_right e (by nlinarith : 2 ≤ n^2)
    calc
      _ ≤ 2 * h N n := by change h N n + 2*e ≤ _; omega
      _ ≤ n * h N n := Nat.mul_le_mul_right _ hn
      _ = _ := nh
  refine ⟨hn, Nat.pow_le_pow_right np hl, nh, ne, fits, wp, gap, strict, ?_⟩
  have dp : (0:ℝ) < ((fSize N n - gSize N n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt strict)
  have low := Nat.ceil_pos.mpr (by positivity :
    0 < (N:ℝ) / ((fSize N n - gSize N n : ℕ) : ℝ))
  have upper : ⌈(N:ℝ) / ((fSize N n - gSize N n : ℕ) : ℝ)⌉₊ ≤ n^3 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ dp).mpr
    exact_mod_cast ne.symm.le.trans (Nat.mul_le_mul_left _ gap)
  change 2 ≤ k N n ∧ k N n ≤ 1 + n^3
  unfold k
  omega

private def root (n : ℕ) := (n:ℝ)^((1:ℝ)/4)

private lemma root_pow (n a : ℕ) : root n ^ a = (n:ℝ)^((a:ℝ)/4) := by
  rw [root, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
    show 1 / 4 * (a:ℝ) = a / 4 by ring]

private lemma fourth (n : ℕ) : root n ^ 4 = n := by rw [root_pow]; norm_num

private lemma root_one (hn : 2 ≤ n) : 1 ≤ root n :=
  Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)

/-- A length counter and full Kt programs still fit at the endpoint `L=6`. -/
private lemma alphabet_bound (r : Range N n) :
    (((2*n+2)*(limit N n+1):ℕ):ℝ) + 2 ≤ 806 * root n^10 := by
  have rz := root_one r.large
  have z6 : 1 ≤ root n^6 := one_le_pow₀ rz
  have z10 : 1 ≤ root n^10 := one_le_pow₀ rz
  have visits : (k N n:ℝ) ≤ 1 + (n:ℝ)^3 := by exact_mod_cast r.visits.2
  have sq : Real.sqrt (k N n) ≤ 2 * root n^6 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, visits.trans ?_⟩
    rw [← fourth n]
    nlinarith only [show 1 ≤ root n^12 from one_le_pow₀ rz]
  have digits : (limit N n:ℝ) + 1 ≤ 201 * root n^6 := by
    have h : (limit N n:ℝ) ≤ 100 * Real.sqrt (k N n) := Nat.floor_le (by positivity)
    linarith only [h,sq,z6]
  have size : 2 * (n:ℝ) + 2 ≤ 4 * root n^4 := by
    rw [fourth]
    have : (2:ℝ) ≤ n := by exact_mod_cast r.large
    linarith
  push_cast
  have e := mul_le_mul size digits (by positivity) (by positivity)
  linarith only [e,z10]

private lemma bins_bound (r : Range N n) :
    1 ≤ (bins N n:ℝ) ∧ (bins N n:ℝ) ≤ 2 * N / root n^24 := by
  have hn : 1 ≤ n := (by omega : 1 ≤ 2).trans r.large
  have np : 0 < n := by omega
  have pos : 0 < N := lt_of_lt_of_le (by positivity) r.size
  have lo : 0 < bins N n := Nat.ceil_pos.mpr (by positivity)
  refine ⟨by exact_mod_cast lo,?_⟩
  have num : (n:ℝ)^6 ≤ N := by exact_mod_cast r.size
  have first := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ) / (n:ℝ)^8)
  have pow : (n:ℝ)^6 ≤ (n:ℝ)^8 :=
    pow_le_pow_right₀ (by exact_mod_cast hn) (by decide)
  have denom : root n ^ 24 = (n:ℝ)^6 := by rw [← fourth n, ← pow_mul]
  rw [denom]
  have le := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) pow
  have one := (one_le_div (by positivity : (0:ℝ) < (n:ℝ)^6)).mpr num
  unfold bins
  rw [mul_div_assoc]
  linarith only [first,le,one]

private theorem q_tendsto : Tendsto q atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [eventually_gt_atTop (2^a : ℕ)] with n hn
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn).le

/-- The fourth-root margin absorbs the cubic logarithm from table width
and threshold. It is enough to prove this at the shortest length `n^6`. -/
private theorem log_margin : ∀ᶠ n : ℕ in atTop, 25792 * (q n:ℝ)^3 ≤ root n := by
  have small := (tendsto_pow_const_div_const_pow_of_one_lt 12
    (by norm_num : (1:ℝ) < 2)).comp q_tendsto
  filter_upwards [small.eventually_lt_const
    (by positivity : (0:ℝ) < 1 / (2 * 25792^4)), eventually_gt_atTop 1] with n hq hn
  have le : (2:ℝ)^q n ≤ 2*n := by
    have h := Nat.pow_pred_clog_lt_self 2 hn
    have pos : 0 < Nat.clog 2 n :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hn)
    have eq : q n = (Nat.clog 2 n).pred + 1 := (Nat.succ_pred_eq_of_pos pos).symm
    rw [eq, pow_succ', mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast h.le
  change (q n:ℝ)^12 / 2^q n < 1 / (2 * 25792^4) at hq
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hq
  have rz := root_one hn
  apply (pow_le_pow_iff_left₀ (by positivity) (by linarith : 0 ≤ root n)
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [fourth]
  linarith only [hq,le]

private lemma space (r : Range N n) (margin : 25792 * (q n:ℝ)^3 ≤ root n) :
    2 * (T n:ℝ) + (((2*n+2)*(limit N n+1):ℕ):ℝ) * bins N n * T n ≤
      ε n * w N n / 2 := by
  let A : ℝ := ((2*n+2)*(limit N n+1):ℕ)
  have qp : (0:ℝ) < q n := Nat.cast_pos.mpr
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using (show 1 < n from r.large)))
  have zp : 0 < root n := zero_lt_one.trans_le (root_one r.large)
  obtain ⟨lo,up⟩ := bins_bound r
  have first : 2 * (T n:ℝ) + A * bins N n * T n ≤ (A+2) * bins N n * T n := by
    linarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (T n))]
  have ww : (N:ℝ) / root n^13 ≤ w N n := by
    rw [root_pow]
    norm_num only [Nat.cast_ofNat]
    exact Nat.le_ceil _
  apply first.trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (alphabet_bound r) up (Nat.cast_nonneg _) (by positivity))
    (Nat.cast_nonneg (T n))).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ww (by unfold ε; positivity : 0 ≤ ε n)) (by norm_num : (0:ℝ) ≤ 2))
  unfold T ε
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg N)]

abbrev D (U : Machine) (N n : ℕ) :=
  Dictionary U N n (fSize N n) (gSize N n) (limit N n)

def terms (U : Machine) (N n : ℕ) : D U N n → Row N :=
  rows U N n (fSize N n) (gSize N n) (limit N n)

/-- Uniform even over choices of the machine. No assumption on the
number of surviving programs or inferred rows. -/
theorem eventually_room :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 6 ≤ L → ∀ U : Machine,
      count (D U (n^L) n) (Fin (bins (n^L) n)) (T n) ≤ 2^(ε n * w (n^L) n / 2) := by
  filter_upwards [log_margin,eventually_ge_atTop 2] with n margin hn
  intro L hl U
  let N := n^L
  let A := (2*n+2)*(limit N n+1)
  apply PhysicalMenu.count_le (A := A) (D := 2 * (T n:ℝ))
  · rw [Real.rpow_natCast]
    exact_mod_cast dictionary_card U N n (fSize N n) (gSize N n) (limit N n)
  · rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    norm_num only [Real.rpow_ofNat]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (Nat.lt_two_pow_self.le : T n ≤ 2^T n)) _
  · rw [Fintype.card_fin]
    exact space (range_of_power hl hn) margin

/-- A single physical predicate; it has no radius, chart, or accuracy
parameter and is independent of any selected geodesic. -/
def rule (U : Machine) (N n : ℕ) (hn : 0 < n) :=
  test (terms U N n) (bin N n hn) n (T n) (h N n + ε n * w N n)

private lemma heavy_terms (U : Machine) (r : Range N n) (a : D U N n) :
    (h N n:ℝ) + w N n ≤ ((univ.filter fun i => terms U N n a i ≠ none).card : ℝ) := by
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (heavy r.strict.le a)

/-- The unused half of the threshold slack remains available after
charging the projection choices and the whole price table. -/
theorem spare_quota (U : Machine) (hn : 0 < n)
    (room : count (D U N n) (Fin (bins N n)) (T n) ≤ 2^(ε n * w N n / 2)) :
    density {x | rule U N n hn x = false} ≤ (2:ℝ)^(-(h N n:ℝ) - ε n * w N n / 2) := by
  apply (rejection_bill (terms U N n) (bin N n hn) hn (T n) _).trans
  apply (mul_le_mul_of_nonneg_right room
    (by positivity : (0:ℝ) ≤ 2^(-((h N n:ℝ) + ε n * w N n)))).trans_eq
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

/-- The cutoff depends only on the requested excess. For each fixed
`L ≥ 6`, eventually `n` is also large enough to encode `L` in the common
query range. Both prices hold simultaneously for the *same* test, for
all disjoint families, with no hypothesis on a menu or its quota. -/
theorem dictionary_quota {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ L : ℕ, 6 ≤ L → ∀ᶠ n : ℕ in atTop,
      L ≤ n ∧ Range (n^L) n ∧ M ≤ n ∧ M ≤ q n ∧ 4 ≤ T n ∧
      ∃ hn : 0 < n, ∀ U : Machine,
        let N := n^L
        let f := rule U N n hn
        let dict := terms U N n
        (∀ x, Mandatory dict x → f x = false) ∧
        density {x | f x = false} ≤ (2:ℝ)^(-(h N n:ℝ)) ∧
        density {x | f x = false} ≤ (2:ℝ)^(-(h N n:ℝ) - ε n * w N n / 2) ∧
        DisjointPricing.Budget dict f 0 (w N n) (rounded n (3/4) / (1-ε n)) ∧
        DisjointPricing.Budget dict f M (w N n) (2+δ) := by
  obtain ⟨M,two,bound⟩ := sharp_physical_family hd
  refine ⟨M,two,?_⟩
  intro L hl
  filter_upwards [eventually_room,eventually_ge_atTop L,eventually_ge_atTop M,
    q_tendsto.eventually_ge_atTop M] with n room size mn mq
  let N := n^L
  have r : Range N n := range_of_power hl (two.trans mn)
  have hn : 0 < n := by omega
  have big : 4 ≤ T n ∧ M ≤ T n := by unfold T; constructor <;> nlinarith
  refine ⟨size,r,mn,mq,big.1,hn,?_⟩
  intro U
  have pos : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have small : ε n ≤ 1 / M := one_div_le_one_div_of_le pos (by exact_mod_cast mq)
  have slack : ε n < 1 := small.trans_lt ((div_lt_one pos).mpr
    (by exact_mod_cast (by omega : 1 < M)))
  have wp : (0:ℝ) < w N n := Nat.cast_pos.mpr r.positive
  have pay : count (D U N n) (Fin (bins N n)) (T n) ≤ 2^(ε n * w N n) := by
    apply (room L hl U).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (half_le_self (by unfold ε; positivity))
  obtain ⟨forced,quota,sharp⟩ := bound (terms U N n) (bin N n hn) n (T n) (h N n)
    (w N n) (ε n) mn big.2 wp small (heavy_terms U r) pay
  exact ⟨forced,quota,spare_quota U hn (room L hl U),
    cyclic_physical_family (terms U N n) (bin N n hn) hn big.1 wp slack (heavy_terms U r),sharp⟩

#check deadline
#print axioms deadline
#check dictionary_card
#print axioms dictionary_card
#check range_of_power
#print axioms range_of_power
#check eventually_room
#print axioms eventually_room
#print axioms bin_size
#check dictionary_quota
#print axioms dictionary_quota

end
end GeodesicConsensus.DictionaryQuota
