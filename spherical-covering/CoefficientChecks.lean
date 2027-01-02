module

public import BernsteinCone

/-! Exact checks at the integer boundary of the angular certificates. The input to
these checks is the transformed grid, not the original calibration proposal. -/

@[expose] public section
namespace SphericalCovering.CoefficientChecks

open BernsteinCone

/-- The auxiliary bound is in units of 1/200: 29 on the right tail, 30 on the
interior and left tail, 36 in the initial low band. -/
structure Rule where
  k : ℤ
  c : ℤ
  aux : ℤ

/-- The integer fields in order: price, weight, first moment, auxiliary. -/
structure Row where
  d : ℤ
  w : ℤ
  z : ℤ
  e : ℤ

def check (r : Rule) (v : Row) : Bool :=
  decide (0 < v.d ∧ 0 < v.w ∧ r.k * v.z ^ 2 < r.c * v.d * v.w ∧
    200 * v.e ^ 2 < r.aux * v.d * v.w)

def Row.adjust (v : Row) (err : ℤ) : Row :=
  ⟨v.d - err, v.w - err, |v.z| + err, |v.e| + err⟩

variable {r : Rule} {v : Row} {s : ℝ}

theorem check_sound (hs : 0 < s) (h : check r v = true) :
    Cone r.k r.c ((r.aux : ℝ) / 2) (v.d / s) (v.w / s) (v.z / s) (v.e / s) := by
  obtain ⟨hd, hw, hz, he⟩ := of_decide_eq_true h
  refine ⟨div_pos (by exact_mod_cast hd) hs, div_pos (by exact_mod_cast hw) hs, ?_, ?_⟩
  · field_simp
    exact_mod_cast hz
  · have he' : (200 : ℝ) * v.e ^ 2 < (r.aux : ℝ) * v.d * v.w := by exact_mod_cast he
    field_simp
    linarith only [he']

/-- Real fields before the allowance. -/
structure Fields where
  d : ℝ
  w : ℝ
  z : ℝ
  e : ℝ

noncomputable def Row.fields (v : Row) (s : ℝ) : Fields :=
  ⟨v.d / s, v.w / s, v.z / s, v.e / s⟩

def Certified (r : Rule) (δ : ℝ) (v : Fields) : Prop :=
  Cone r.k r.c ((r.aux : ℝ) / 2) (v.d - δ) (v.w - δ) (|v.z| + δ) (|v.e| + δ)

theorem adjusted_sound {err : ℤ} (hs : 0 < s) (h : check r (v.adjust err) = true) :
    Certified r (err / s) (v.fields s) := by
  simpa only [Certified, Row.adjust, Row.fields, Int.cast_add, Int.cast_sub, Int.cast_abs,
    sub_div, add_div, abs_div, abs_of_pos hs] using check_sound hs h

/-- The soundness statement for evaluation uses only errors in the four functions.
The same tensor weights must be used for all four coefficient fields. -/
theorem evaluate {ι : Type*} [Fintype ι] (w : Weights ι) {f : ι → Fields}
    {K δ d W N e : ℝ} (hk : 0 ≤ K) (hk' : K ≤ r.k) (test : ∀ i, Certified r δ (f i))
    (hd : w.mean (fun i => (f i).d) - δ ≤ d) (hW : w.mean (fun i => (f i).w) - δ ≤ W)
    (hN : |N - w.mean (fun i => (f i).z)| ≤ δ) (he : |e - w.mean (fun i => (f i).e)| ≤ δ) :
    Cone K r.c ((r.aux : ℝ) / 2) d W N e :=
  uniform w hk hk' test hd hW hN he

/-- `base` includes the retained 68-bit scale and the two common transforms.
`factor` clears the remaining denominators of the price and auxiliary fields.
`units` is the reciprocal of the desired function error. -/
structure Format where
  rule : Rule
  base : ℕ
  factor : ℕ
  units : ℕ

def Format.scale (p : Format) : ℕ := p.base * p.factor

def Format.err (p : Format) : ℤ := ↑(p.scale / p.units + 1)

def bridge : Format := ⟨⟨18, 2500, 30⟩, 2^(68+2*100), 2^(2*246), 500000⟩

def lastBridge : Format := { bridge with rule := ⟨30, 2500, 30⟩, units := 250000 }

def low (k : ℤ) : Format := ⟨⟨k, 2000, 30⟩, 2^(68+2*88), 2^88, 1000000⟩

def binomialLCM (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc i => Nat.lcm acc (n.fast_choose i)) 1

def wide : Format :=
  ⟨⟨24, 2000, 30⟩, 2^(68+2*88), binomialLCM 63 * binomialLCM 50 * 2^232, 1000000⟩

theorem Format.allowance (p : Format) (hs : 0 < p.scale) (hu : 0 < p.units) :
    1 / (p.units : ℝ) < (p.err : ℝ) / p.scale := by
  have hd := Nat.div_add_mod p.scale p.units
  have hr := Nat.mod_lt p.scale hu
  have h : p.scale < (p.scale / p.units + 1) * p.units := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ p.units]
    omega
  rw [div_lt_div_iff₀ (by exact_mod_cast hu) (by exact_mod_cast hs), one_mul, Format.err]
  exact_mod_cast h

/-- `none` uses the mass; `some a` means the multiplier `a / 100`.
Integer division here is floor division, also for negative inputs. -/
def weight (α : Option ℤ) (m q : ℤ) : ℤ :=
  match α with
  | none => m
  | some a => a * q / 100 - m

theorem weight_floor (a m q : ℤ) :
    (weight (some a) m q : ℝ) ≤ (a : ℝ) / 100 * q - m := by
  have h : ((a * q / 100 : ℤ) : ℝ) * 100 ≤ (a : ℝ) * q := by
    exact_mod_cast Int.ediv_mul_le (a * q) (by decide : (100 : ℤ) ≠ 0)
  rw [weight, Int.cast_sub]
  linarith only [h]

/-- One transformed `w`-slice. The outer index flattens `(y, λ)`, with `λ`
fastest. The inner index is `x` and varies fastest of all. The final three
vectors do not depend on `(y, λ)`. -/
structure Grid (outer inner : ℕ) where
  d : Vector ℤ (outer * inner)
  e : Vector ℤ (outer * inner)
  m : Vector ℤ inner
  z : Vector ℤ inner
  q : Vector ℤ inner

variable {a b : ℕ}

def flat (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have h := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h⟩

def Grid.read (g : Grid a b) (p : Format) (α : Option ℤ) (i : Fin a) (j : Fin b) : Row :=
  ⟨g.d.get (flat i j), weight α (g.m.get j) (g.q.get j) * p.factor,
   g.z.get j * p.factor, g.e.get (flat i j)⟩

def checkGrid (p : Format) (α : Option ℤ) (g : Grid a b) : Bool :=
  (List.finRange a).all fun i => (List.finRange b).all fun j =>
    check p.rule ((g.read p α i j).adjust p.err)

theorem checkGrid_sound {p : Format} {α : Option ℤ} {g : Grid a b}
    (hs : 0 < p.scale) (h : checkGrid p α g = true) (i : Fin a) (j : Fin b) :
    Certified p.rule ((p.err : ℝ) / p.scale) ((g.read p α i j).fields p.scale) := by
  apply adjusted_sound (by exact_mod_cast hs)
  exact List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) j (List.mem_finRange _)

/-- Sizes of the flattened slices in the two affine verifiers and the wide
uniform verifier. The latter uses the same two linear forms after unweaving
the two adjacent `x`-blocks of each row. -/
abbrev BridgeGrid := Grid (86 * 70) 107
abbrev LastBridgeGrid := Grid (98 * 84) 126
abbrev WideGrid := Grid (51 * 64) 97

/-! Exact conversion of the last monomial variable in the wide uniform box. -/

private theorem lcm_prefix (n k : ℕ) (hk : k ≤ n + 1) :
    let g := (List.range k).foldl (fun acc i => Nat.lcm acc (n.choose i)) 1
    0 < g ∧ ∀ j < k, n.choose j ∣ g := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hp, hd⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨Nat.lcm_pos hp (Nat.choose_pos (by omega)), fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact (hd j h).trans (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _

theorem binomialLCM_spec (n : ℕ) :
    0 < binomialLCM n ∧ ∀ j ≤ n, n.choose j ∣ binomialLCM n := by
  rw [binomialLCM, ← Nat.choose_eq_fast_choose]
  have h := lcm_prefix n (n + 1) le_rfl
  exact ⟨h.1, fun j hj => h.2 j (Nat.lt_succ_of_le hj)⟩

theorem wide_denominators :
    binomialLCM 50 = 60765578514627386400 ∧
    binomialLCM 63 = 18472920064106597929865025 := by
  decide +kernel

private theorem get_ofFn {α : Type} (f : Fin a → α) (i : Fin a) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

private theorem flat_div (i : Fin a) (j : Fin b) : (flat i j).divNat = i := by
  apply Fin.ext
  change (i.val * b + j.val) / b = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,
    Nat.add_zero]

private theorem flat_mod (i : Fin a) (j : Fin b) : (flat i j).modNat = j := by
  apply Fin.ext
  change (i.val * b + j.val) % b = j.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- `qs` in the coupled verifier. Compute `G` once for the full matrix.
The binomial is automatically zero below the diagonal. -/
def qBasis (n count : ℕ) : Vector (Vector ℕ count) (n + 1) :=
  let g := binomialLCM n
  Vector.ofFn fun i => Vector.ofFn fun j =>
    i.val.fast_choose j.val * (g / n.fast_choose j.val)

theorem qBasis_entry {n count : ℕ} (hc : count ≤ n + 1) (i : Fin (n + 1)) (j : Fin count) :
    (((qBasis n count).get i).get j : ℝ) / binomialLCM n =
      (i.val.choose j.val : ℝ) / n.choose j.val := by
  have hj := Nat.le_of_lt_succ (j.isLt.trans_le hc)
  have hg := binomialLCM_spec n
  rw [qBasis, get_ofFn, get_ofFn, ← Nat.choose_eq_fast_choose]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hg.1.ne')
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')).mpr
  exact_mod_cast (show i.val.choose j.val * (binomialLCM n / n.choose j.val) * n.choose j.val =
    i.val.choose j.val * binomialLCM n by
      rw [Nat.mul_assoc, Nat.div_mul_cancel (hg.2 _ hj)])

/-- One output entry of the exact matrix product. -/
def qContract {rows count : ℕ} (matrix : Vector (Vector ℕ count) rows)
    (coeff : Fin count → ℤ) (i : Fin rows) : ℤ :=
  ∑ j, ((matrix.get i).get j : ℤ) * coeff j

/-- Integer contraction followed by Bernstein evaluation equals evaluation
of the original power polynomial with the common factor `G` restored. -/
theorem qContract_eval {n count : ℕ} (hc : count ≤ n + 1) (coeff : Fin count → ℤ)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (scale : ℝ) :
    (bernstein n y hy hy').mean (fun i => (qContract (qBasis n count) coeff i : ℝ) / scale) =
      ∑ j, y ^ j.val * ((coeff j : ℝ) * binomialLCM n / scale) := by
  have hg : (binomialLCM n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (binomialLCM_spec n).1.ne'
  simp only [Weights.mean, qContract, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← bernstein_monomial (Nat.le_of_lt_succ (j.isLt.trans_le hc)) hy hy',
    Weights.mean, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← qBasis_entry hc i j]
  field_simp

/-- The matrix called `coeff` just before `qs * coeff`. At each λ index its
columns contain an `x`-block for `d`, then one for `e`. The moment inputs have
already undergone only the two fixed basis transforms. -/
structure BeforeY (count lam inner : ℕ) where
  coeff : Vector (Vector ℤ (lam * (2 * inner))) count
  m : Vector ℤ inner
  z : Vector ℤ inner
  q : Vector ℤ inner

namespace BeforeY

variable {count lam inner n : ℕ} (g : BeforeY count lam inner)

def column (which : Fin 2) (l : Fin lam) (j : Fin inner) (h : Fin count) : ℤ :=
  (g.coeff.get h).get (flat l (flat which j))

def pack (matrix : Vector (Vector ℕ count) (n + 1)) (which : Fin 2) :
    Vector ℤ (((n + 1) * lam) * inner) :=
  Vector.ofFn fun i => qContract matrix
    (g.column which i.divNat.modNat i.modNat) i.divNat.divNat

def convert (n : ℕ) : Grid ((n + 1) * lam) inner :=
  let qs := qBasis n count
  ⟨g.pack qs 0, g.pack qs 1, g.m, g.z, g.q⟩

theorem pack_get (matrix : Vector (Vector ℕ count) (n + 1)) (which : Fin 2)
    (i : Fin (n + 1)) (l : Fin lam) (j : Fin inner) :
    (g.pack matrix which).get (flat (flat i l) j) = qContract matrix (g.column which l j) i := by
  rw [pack, get_ofFn, flat_div, flat_mod, flat_div, flat_mod]

noncomputable def fields (n : ℕ) (p : Format) (α : Option ℤ) (l : Fin lam) (j : Fin inner)
    (y : ℝ) : Fields :=
  let eval := fun which => ∑ h, y ^ h.val *
    ((g.column which l j h : ℝ) * binomialLCM n / p.scale)
  ⟨eval 0, ((weight α (g.m.get j) (g.q.get j) * p.factor : ℤ) : ℝ) / p.scale,
    ((g.z.get j * p.factor : ℤ) : ℝ) / p.scale, eval 1⟩

/-- A successful integer check certifies the input *power* polynomial for
every `y ∈ [0,1]`, without any premise on rounding of the `y` conversion. -/
theorem convert_sound {p : Format} {α : Option ℤ} (hc : count ≤ n + 1)
    (hs : 0 < p.scale) (hk : 0 ≤ p.rule.k) (test : checkGrid p α (g.convert n) = true)
    (l : Fin lam) (j : Fin inner) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Certified p.rule ((p.err : ℝ) / p.scale) (g.fields n p α l j y) := by
  have h := fun i => checkGrid_sound hs test (flat i l) j
  simp only [Certified, Grid.read, convert, Row.fields, pack_get] at h
  let w := bernstein n y hy hy'
  have hK : (0 : ℝ) ≤ p.rule.k := by exact_mod_cast hk
  have hδ : (0 : ℝ) ≤ (p.err : ℝ) / p.scale := by
    unfold Format.err
    positivity
  have hm := mixture w hK h
  rw [Weights.mean_sub, Weights.mean_const, Weights.mean_const, Weights.mean_const,
    Weights.mean_add, Weights.mean_const] at hm
  simp only [Certified, fields]
  rw [← qContract_eval hc (g.column 0 l j) hy hy', ← qContract_eval hc (g.column 1 l j) hy hy']
  apply hm.widen hK le_rfl le_rfl le_rfl
  · rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hδ)]
  · rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hδ)]
    exact add_le_add (w.abs_mean_le _) le_rfl

end BeforeY

abbrev WideBeforeY := BeforeY 42 64 97

def checkWide (α : Option ℤ) (g : WideBeforeY) : Bool := checkGrid wide α (g.convert 50)

theorem wide_scale_pos : 0 < wide.scale := by
  have hp := (binomialLCM_spec 63).1
  have hq := (binomialLCM_spec 50).1
  unfold Format.scale wide
  positivity

/-- The exact dimensions and denominators used for `18 ≤ K ≤ 24`. -/
theorem checkWide_sound {α : Option ℤ} {g : WideBeforeY} (test : checkWide α g = true)
    (l : Fin 64) (j : Fin 97) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Certified wide.rule ((wide.err : ℝ) / wide.scale) (g.fields 50 wide α l j y) := by
  exact g.convert_sound (by decide) wide_scale_pos (by decide) test l j hy hy'

/-! The small uniform boxes retain the power basis in λ. The initial test
uses the whole interval `[-1,1]`; after bisection, all monomial intervals
are one-sided. Keeping a separate interval for each power avoids dependency
on the signs of the coefficients. -/

structure Segment where
  lo : ℤ
  hi : ℤ

namespace Segment

def Holds (v : Segment) (x : ℝ) : Prop := (v.lo : ℝ) ≤ x ∧ x ≤ v.hi

def point (z : ℤ) : Segment := ⟨z, z⟩

def add (v w : Segment) : Segment := ⟨v.lo + w.lo, v.hi + w.hi⟩

def mul (v w : Segment) : Segment :=
  ⟨min (min (v.lo * w.lo) (v.hi * w.lo)) (min (v.lo * w.hi) (v.hi * w.hi)),
   max (max (v.lo * w.lo) (v.hi * w.lo)) (max (v.lo * w.hi) (v.hi * w.hi))⟩

variable {v w : Segment} {x y : ℝ}

theorem singleton (z : ℤ) : (point z).Holds z := ⟨le_rfl, le_rfl⟩

theorem Holds.add (hx : v.Holds x) (hy : w.Holds y) : (v.add w).Holds (x + y) := by
  simp only [Segment.add, Holds, Int.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem scalar (hx : v.Holds x) (c : ℝ) :
    min (v.lo * c) (v.hi * c) ≤ x * c ∧ x * c ≤ max (v.lo * c) (v.hi * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hc),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hc)⟩

theorem Holds.mul (hx : v.Holds x) (hy : w.Holds y) : (v.mul w).Holds (x * y) := by
  have hl := scalar hx w.lo
  have hr := scalar hx w.hi
  have h := scalar hy x
  rw [mul_comm _ x, mul_comm _ x, mul_comm y x] at h
  simp only [Segment.mul, Holds, Int.cast_min, Int.cast_max, Int.cast_mul]
  exact ⟨(min_le_min hl.1 hr.1).trans h.1, h.2.trans (max_le_max hl.2 hr.2)⟩

end Segment

structure Cell where
  num : Segment
  den : ℕ

def Cell.Contains (c : Cell) (u : ℝ) : Prop :=
  0 < c.den ∧ c.num.Holds (c.den * u)

def Cell.left (c : Cell) : Cell := ⟨⟨2*c.num.lo, c.num.lo+c.num.hi⟩, 2*c.den⟩
def Cell.right (c : Cell) : Cell := ⟨⟨c.num.lo+c.num.hi, 2*c.num.hi⟩, 2*c.den⟩

theorem Cell.split {c : Cell} {u : ℝ} (hu : c.Contains u) :
    c.left.Contains u ∨ c.right.Contains u := by
  have hd : 0 < 2 * c.den := Nat.mul_pos (by decide) hu.1
  obtain ⟨hl, hr⟩ := hu.2
  rcases le_total (2 * (c.den : ℝ) * u) ((c.num.lo : ℝ) + c.num.hi) with h | h
  · left
    refine ⟨hd, ?_⟩
    simp only [left, Segment.Holds, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith only [hl], h⟩
  · right
    refine ⟨hd, ?_⟩
    simp only [right, Segment.Holds, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨h, by linarith only [hr]⟩

/-- Alternating `d,e` entries of `middle.py`, grouped in pairs. The `w,z`
fields include the last common shift, but not the function allowance. -/
structure PowerRow where
  head : ℤ × ℤ
  tail : List (ℤ × ℤ)
  w : ℤ
  z : ℤ

abbrev Project := ℤ × ℤ → ℤ

noncomputable def poly (f : Project) (u : ℝ) : List (ℤ × ℤ) → ℝ
  | [] => 0
  | h :: t => (f h : ℝ) + u * poly f u t

/-- `power` is the range of the current numerator power. Every term is
brought to denominator `den ^ tail.length` relative to the initial power. -/
def tailRange (c : Cell) (f : Project) (power : Segment) : List (ℤ × ℤ) → Segment
  | [] => .point 0
  | h :: t =>
    let next := power.mul c.num
    (next.mul (.point (f h * c.den ^ t.length))).add (tailRange c f next t)

theorem tailRange_sound {c : Cell} {u : ℝ} (hu : c.Contains u) (f : Project)
    (t : List (ℤ × ℤ)) {power : Segment} {p : ℝ} (hp : power.Holds p) :
    (tailRange c f power t).Holds ((c.den : ℝ) ^ t.length * p * u * poly f u t) := by
  induction t generalizing power p with
  | nil => simp [tailRange, poly, Segment.Holds, Segment.point]
  | cons h t ih =>
    have hn := hp.mul hu.2
    have hb := (hn.mul (Segment.singleton (f h * c.den ^ t.length))).add (ih hn)
    rw [tailRange, List.length_cons, poly]
    convert hb using 1
    push_cast
    ring

def PowerRow.range (v : PowerRow) (c : Cell) (f : Project) : Segment :=
  (Segment.point (f v.head * c.den ^ v.tail.length)).add
    (tailRange c f (.point 1) v.tail)

noncomputable def PowerRow.eval (v : PowerRow) (f : Project) (u : ℝ) : ℝ :=
  poly f u (v.head :: v.tail)

theorem PowerRow.range_sound (v : PowerRow) {c : Cell} {u : ℝ}
    (hu : c.Contains u) (f : Project) :
    (v.range c f).Holds ((c.den : ℝ) ^ v.tail.length * v.eval f u) := by
  have h := (Segment.singleton (f v.head * c.den ^ v.tail.length)).add
    (tailRange_sound hu f v.tail (Segment.singleton 1))
  unfold range eval
  rw [poly]
  convert h using 1
  push_cast
  ring

def PowerRow.bounds (v : PowerRow) (p : Format) (c : Cell) : Row :=
  let m : ℤ := c.den ^ v.tail.length
  let e := v.range c Prod.snd
  ⟨(v.range c Prod.fst).lo - p.err * m, (v.w - p.err) * m,
    (|v.z| + p.err) * m, max e.hi (-e.lo) + p.err * m⟩

noncomputable def PowerRow.fields (v : PowerRow) (p : Format) (u : ℝ) : Fields :=
  ⟨v.eval Prod.fst u / p.scale, v.w / (p.scale : ℝ),
    v.z / (p.scale : ℝ), v.eval Prod.snd u / p.scale⟩

private theorem scaled_sound {D W Z E err m : ℤ} {x y : ℝ} (hs : 0 < s)
    (hm : 0 < (m : ℝ)) (hk : 0 ≤ (r.k : ℝ)) (herr : 0 ≤ (err : ℝ))
    (hd : (D : ℝ) ≤ m * x) (he : (m : ℝ) * |y| ≤ E)
    (h : check r ⟨D - err * m, (W - err) * m, (|Z| + err) * m, E + err * m⟩ = true) :
    Certified r (err / s) ⟨x / s, W / s, Z / s, y / s⟩ := by
  have h' := check_sound (mul_pos hm hs) h
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_abs] at h'
  unfold Certified
  apply h'.widen hk le_rfl
  · dsimp
    field_simp
    linarith only [hd]
  · dsimp
    field_simp
    exact le_rfl
  · dsimp
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (div_nonneg herr hs.le)), abs_div, abs_of_pos hs]
    field_simp
    exact le_rfl
  · dsimp
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (div_nonneg herr hs.le)), abs_div, abs_of_pos hs]
    field_simp
    linarith only [he]

theorem PowerRow.bounds_sound {p : Format} {c : Cell} {u : ℝ} {v : PowerRow}
    (hs : 0 < p.scale) (hk : 0 ≤ p.rule.k) (hu : c.Contains u)
    (h : check p.rule (v.bounds p c) = true) :
    Certified p.rule ((p.err : ℝ) / p.scale) (v.fields p u) := by
  have hm : 0 < (c.den : ℝ) ^ v.tail.length := pow_pos (by exact_mod_cast hu.1) _
  refine scaled_sound (s := p.scale) (x := v.eval Prod.fst u) (y := v.eval Prod.snd u)
    (by exact_mod_cast hs) ?_ (by exact_mod_cast hk) ?_ ?_ ?_ h
  · push_cast
    exact hm
  · unfold Format.err
    positivity
  · push_cast
    exact (v.range_sound hu Prod.fst).1
  · obtain ⟨hl, hr⟩ := v.range_sound hu Prod.snd
    push_cast
    rw [← abs_of_pos hm, ← abs_mul, abs_le]
    have hmax := le_max_right ((v.range c Prod.snd).hi : ℝ) (-((v.range c Prod.snd).lo : ℝ))
    exact ⟨by linarith only [hl, hmax], hr.trans (le_max_left _ _)⟩

/-- Depth six from `[-1,1]` permits a terminal denominator of 64. -/
def checkPower (p : Format) (v : PowerRow) (c : Cell) : ℕ → Bool
  | 0 => check p.rule (v.bounds p c)
  | n + 1 => check p.rule (v.bounds p c) ||
      (checkPower p v c.left n && checkPower p v c.right n)

theorem checkPower_sound {p : Format} {c : Cell} {u : ℝ} {v : PowerRow} {depth : ℕ}
    (hs : 0 < p.scale) (hk : 0 ≤ p.rule.k) (hu : c.Contains u)
    (h : checkPower p v c depth = true) :
    Certified p.rule ((p.err : ℝ) / p.scale) (v.fields p u) := by
  induction depth generalizing c with
  | zero => exact PowerRow.bounds_sound hs hk hu (by simpa only [checkPower] using h)
  | succ n ih =>
    simp only [checkPower, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact PowerRow.bounds_sound hs hk hu h
    rcases Cell.split hu with h | h
    · exact ih h hl
    · exact ih h hr

/-! Complete evaluation of a transformed cell. -/

section Evaluation

variable {ι : Type*} [Fintype ι] {p : Format} {K : ℝ}

/-- The required analytic input is a pointwise comparison to the polynomial,
not an assertion about signs between interpolation nodes. -/
structure Accuracy (p : Format) (w : Weights ι) (f : ι → Fields) (v : Fields) : Prop where
  price : w.mean (fun i => (f i).d) - 1 / p.units ≤ v.d
  weight : w.mean (fun i => (f i).w) - 1 / p.units ≤ v.w
  moment : |v.z - w.mean (fun i => (f i).z)| ≤ 1 / p.units
  auxiliary : |v.e - w.mean (fun i => (f i).e)| ≤ 1 / p.units

theorem Accuracy.evaluate {w : Weights ι} {f : ι → Fields} {x : Fields}
    (h : Accuracy p w f x) (hs : 0 < p.scale) (hu : 0 < p.units)
    (hk : 0 ≤ K) (hk' : K ≤ p.rule.k)
    (test : ∀ i, Certified p.rule ((p.err : ℝ) / p.scale) (f i)) :
    Cone K p.rule.c ((p.rule.aux : ℝ) / 2) x.d x.w x.z x.e := by
  have hδ := (p.allowance hs hu).le
  exact CoefficientChecks.evaluate w hk hk' test
    ((sub_le_sub_left hδ _).trans h.price) ((sub_le_sub_left hδ _).trans h.weight)
    (h.moment.trans hδ) (h.auxiliary.trans hδ)

variable {n : ℕ} {α : Option ℤ}

def checkSlices (p : Format) (α : Option ℤ) (g : Fin n → Grid a b) : Bool :=
  (List.finRange n).all fun i => checkGrid p α (g i)

noncomputable def gridFields (p : Format) (α : Option ℤ) (g : Fin n → Grid a b)
    (i : Fin n × Fin a × Fin b) : Fields :=
  ((g i.1).read p α i.2.1 i.2.2).fields p.scale

theorem grid_evaluate {g : Fin n → Grid a b} {w : Weights (Fin n × Fin a × Fin b)} {x : Fields}
    (hs : 0 < p.scale) (hu : 0 < p.units) (hk : 0 ≤ K) (hk' : K ≤ p.rule.k)
    (test : checkSlices p α g = true) (h : Accuracy p w (gridFields p α g) x) :
    Cone K p.rule.c ((p.rule.aux : ℝ) / 2) x.d x.w x.z x.e := by
  apply h.evaluate hs hu hk hk'
  intro i
  exact checkGrid_sound hs (List.all_eq_true.mp test i.1 (List.mem_finRange i.1)) i.2.1 i.2.2

/-- Eliminate the whole final transform from the analytic obligation: only
the pre-conversion power coefficients appear in `Accuracy`. -/
theorem wide_evaluate {g : Fin n → WideBeforeY} {w : Weights (Fin n × Fin 64 × Fin 97)}
    {x : Fields} {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (hk : 0 ≤ K) (hk' : K ≤ 24)
    (test : (List.finRange n).all (fun i => checkWide α (g i)) = true)
    (h : Accuracy wide w (fun i => (g i.1).fields 50 wide α i.2.1 i.2.2 y) x) :
    Cone K 2000 15 x.d x.w x.z x.e := by
  have hmax : K ≤ (wide.rule.k : ℝ) := by
    change K ≤ ((24 : ℤ) : ℝ)
    simpa only [Int.cast_ofNat] using hk'
  have hc := h.evaluate wide_scale_pos (by decide) hk hmax (fun i =>
    checkWide_sound (List.all_eq_true.mp test i.1 (List.mem_finRange _)) i.2.1 i.2.2 hy hy')
  change Cone K ((2000 : ℤ) : ℝ) (((30 : ℤ) : ℝ) / 2) x.d x.w x.z x.e at hc
  norm_num at hc
  exact hc

/-- The power rows are flattened over the common `(w,q,x)` Bernstein indices.
Each row can succeed at a different depth. -/
def checkPowerTable (p : Format) (c : Cell) (depth : ℕ) (rows : Fin n → PowerRow) : Bool :=
  (List.finRange n).all fun i => checkPower p (rows i) c depth

theorem power_evaluate {c : Cell} {u : ℝ} {depth : ℕ} {rows : Fin n → PowerRow}
    {w : Weights (Fin n)} {x : Fields}
    (hs : 0 < p.scale) (hunits : 0 < p.units) (hk : 0 ≤ K) (hk' : K ≤ p.rule.k)
    (test : checkPowerTable p c depth rows = true) (hu : c.Contains u)
    (h : Accuracy p w (fun i => (rows i).fields p u) x) :
    Cone K p.rule.c ((p.rule.aux : ℝ) / 2) x.d x.w x.z x.e := by
  apply h.evaluate hs hunits hk hk'
  intro i
  have hmax : 0 ≤ p.rule.k := by exact_mod_cast hk.trans hk'
  exact checkPower_sound hs hmax hu (List.all_eq_true.mp test i (List.mem_finRange i))

end Evaluation

/-! Concrete endpoint data. For each of the two bridges take the four
`(i,j) = (0,0), (0,15), (1023,0), (1023,15)` parameter cells of `tails.py`.
Round outwards in units of 10⁻⁸. The right-tail row is
`(p,W,√k,|a|)`; the left-tail rows are `(price,W,1+rho*m,max(|a1|,|a2|))`
in loop order `(l,lam,m)`. A consecutive run is enclosed by taking the
minimum of each positive field and the maximum of each absolute field.
Only the integer inequalities on these enclosures are kernel-checked here,
not the preceding Arb construction of the enclosures. -/

structure TailCell where
  positive : Row
  split : ℕ
  first : Row
  second : Row

def rightRule : Rule := ⟨1, 2500, 29⟩
def leftRule : Rule := ⟨1, 2500, 30⟩

def TailCell.negative (v : TailCell) (idx : ℕ) : Row :=
  if idx < v.split then v.first else v.second

def TailCell.valid (count : ℕ) (v : TailCell) : Bool :=
  decide (0 < v.split ∧ v.split < count) && check rightRule v.positive &&
    check leftRule v.first && check leftRule v.second

def bridgeCorners : List TailCell :=
  [⟨⟨73130928271, 146669597953, 346494725, 183386459⟩, 414,
    ⟨13296068, 1311752138, 191045061, 49151200⟩, ⟨576752287, 1311752138, 191045061, 108962375⟩⟩,
   ⟨⟨180652343811, 361688806303, 346494725, 178308361⟩, 414,
    ⟨10000985, 1311752138, 191682548, 44204943⟩, ⟨547944918, 1311752138, 191682548, 106382890⟩⟩,
   ⟨⟨1917008982, 4561057314, 424264070, 247231262⟩, 426,
    ⟨10328295, 1972620022, 214843501, 53319994⟩, ⟨978195288, 1972620022, 214843501, 116539187⟩⟩,
   ⟨⟨3812887246, 8312121100, 424264070, 238868246⟩, 422,
    ⟨6265282, 1972620022, 215647621, 40761769⟩, ⟨809819289, 1972620022, 215647621, 117717378⟩⟩]

def lastCorners : List TailCell :=
  [⟨⟨205102702749, 410785826425, 489957748, 220287946⟩, 610,
    ⟨8390975, 2634167881, 234599521, 50803513⟩, ⟨1260316288, 2634167881, 234599521, 105856663⟩⟩,
   ⟨⟨253056686824, 506685341408, 489957748, 218744963⟩, 610,
    ⟨7861874, 2634167881, 234709590, 49514697⟩, ⟨1249168456, 2634167881, 234709590, 105213169⟩⟩,
   ⟨⟨6066985465, 12926730662, 547722559, 257514526⟩, 614,
    ⟨7059441, 3294138553, 251771581, 53744728⟩, ⟨1651625419, 3294138553, 251771581, 111172119⟩⟩,
   ⟨⟨7036047178, 14852708212, 547722559, 255344533⟩, 614,
    ⟨6461734, 3294138553, 251895693, 52007068⟩, ⟨1634973603, 3294138553, 251895693, 110358660⟩⟩]

theorem corner_checks :
    bridgeCorners.all (TailCell.valid 440) = true ∧ lastCorners.all (TailCell.valid 624) = true := by
  decide +kernel

def Enclosed (v : Row) (f : Fields) : Prop :=
  v.d / (10^8 : ℝ) ≤ f.d ∧ v.w / (10^8 : ℝ) ≤ f.w ∧
  |f.z| ≤ v.z / (10^8 : ℝ) ∧ |f.e| ≤ v.e / (10^8 : ℝ)

private theorem enclosure_sound {v : Row} {f : Fields} {a : ℤ}
    (h : check ⟨1, 2500, a⟩ v = true) (hf : Enclosed v f) :
    Cone 1 2500 ((a : ℝ) / 2) f.d f.w f.z f.e := by
  have hc := check_sound (show (0 : ℝ) < 10^8 by norm_num) h
  unfold Enclosed at hf
  norm_num at hc hf
  exact hc.widen zero_le_one le_rfl hf.1 hf.2.1 hf.2.2.1 hf.2.2.2

/-- Apply the checked bounds to all four corners of the two tail parameters
and to every Bernstein mixture. No assumption about signs of the raw
auxiliary fields is needed. -/
theorem corner_evaluate {n : ℕ} {cell : TailCell}
    (hc : (cell ∈ bridgeCorners ∧ n = 440) ∨ (cell ∈ lastCorners ∧ n = 624))
    {pos : Fields} {neg : Fin n → Fields}
    (hp : Enclosed cell.positive pos)
    (hn : ∀ i, Enclosed (cell.negative i.val) (neg i)) (w : Weights (Fin n)) :
    Cone 1 2500 14.5 pos.d pos.w pos.z pos.e ∧
    Cone 1 2500 15 (w.mean fun i => (neg i).d) (w.mean fun i => (neg i).w)
      (w.mean fun i => (neg i).z) (w.mean fun i => (neg i).e) := by
  have hv : TailCell.valid n cell = true := by
    rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact List.all_eq_true.mp corner_checks.1 _ h
    · exact List.all_eq_true.mp corner_checks.2 _ h
  simp only [TailCell.valid, Bool.and_eq_true] at hv
  constructor
  · have h := enclosure_sound (a := 29) hv.1.1.2 hp
    norm_num at h ⊢
    exact h
  · apply mixture w zero_le_one
    intro i
    have h : check leftRule (cell.negative i.val) = true := by
      unfold TailCell.negative
      split
      · exact hv.1.2
      · exact hv.2
    have he := enclosure_sound (a := 30) h (hn i)
    norm_num at he
    exact he

end SphericalCovering.CoefficientChecks
