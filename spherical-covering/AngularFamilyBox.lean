module

public import AngularRootIntegerMatrix

@[expose] public section

/-! Bound a signed bivariate family by converting only the radial variable
from powers to Bernstein controls. The other variable is in `[-1,1]`, so
its powers cost at most one. Rows index radial powers, columns index the
second variable, exactly as in `IntegerMatrix.coeff₂`. -/

namespace SphericalCovering.AngularLoss.AngularRoot.Cell.FamilyBox
open BernsteinCone Finset IntegerMatrix Set

/-- Consume a row's integer budget, stopping at the first overrun. Missing
entries are zero and no coefficient past the requested width is charged. -/
def line : ℕ → ℤ → List ℤ → Bool
  | 0, b, _ | _+1, b, [] => decide (0 ≤ b)
  | k+1, b, x::xs => decide (|x| ≤ b) && line k (b-|x|) xs

/-- One shared radial matrix and a common integer budget. No spatial
transform or intermediate matrix is formed. `dz` is the degree, not width. -/
def check (B : Basis) (dz : ℕ) (den num scale : ℤ) (p : List (List ℤ)) : Bool :=
  decide (0 < den ∧ 0 < scale) &&
    let budget := num * (den * B.den) / scale
    B.rows.all (fun u => line (dz+1) budget (left u p))

/-- Exact check for `|p/den| ≤ num/scale` on `[0,2.33] × [-1,1]`, with
both degrees inclusive. As in `Transform.eval`, powers outside this
rectangle are discarded, not certified as part of the polynomial. -/
def scan (dr dz : ℕ) (den num scale : ℤ) (p : List (List ℤ)) : Bool :=
  check (Basis.matrix dr 0 233 100) dz den num scale p

variable {dr dz k : ℕ} {b den num scale : ℤ} {xs : List ℤ} {p : List (List ℤ)}
  {r z t : ℝ} {B : Basis}

private lemma line_bound (h : line k b xs = true) :
    ∑ j ∈ range k, |xs[j]?.getD 0| ≤ b := by
  induction k generalizing b xs with
  | zero => simpa [line] using h
  | succ k ih =>
    cases xs with
    | nil => simpa [line] using h
    | cons x xs =>
      rw [line,Bool.and_eq_true] at h
      rw [sum_range_succ']
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
      exact le_sub_iff_add_le.mp (ih h.2)

private lemma line_eval (hd : 0 < den) (hs : 0 < scale)
    (h : line (dz+1) (num*den/scale) xs = true) (hz : z ∈ Icc (-1:ℝ) 1) :
    |∑ j ∈ range (dz+1), ((xs[j]?.getD 0:ℤ):ℝ)/den * z^j| ≤ (num:ℝ)/scale := by
  have hd' : 0 < (den:ℝ) := by exact_mod_cast hd
  have hs' : 0 < (scale:ℝ) := by exact_mod_cast hs
  have hi := (Int.le_ediv_iff_mul_le hs).mp (line_bound h)
  have hu : (∑ j ∈ range (dz+1), |((xs[j]?.getD 0:ℤ):ℝ)|) * scale ≤ (num:ℝ)*den := by
    exact_mod_cast hi
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ j ∈ range (dz+1), |((xs[j]?.getD 0:ℤ):ℝ)| / den) ?_ ?_)
  · refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_div,abs_of_pos hd',abs_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz))
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hd' hs']
  exact hu

/-- A single integer transform supplies one power coefficient of the
polynomial at each radial Bernstein control. -/
private lemma entry (hB : B.Valid dr 0 t) (i : Fin (dr+1)) (j : ℕ) :
    (((left (B.rows[i.val]?.getD []) p)[j]?.getD 0:ℤ):ℝ) / ((den*B.den:ℤ):ℝ) =
      ∑ a ∈ range (dr+1), coeff₂ den p a j * Transform.control dr 0 t i a := by
  have hi := Nat.le_of_lt_succ i.isLt
  have hp : 0 < (B.den:ℝ) := by exact_mod_cast hB.pos
  rw [left_eq,hB.width _ hi,Int.cast_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [Int.cast_mul,hB.entry _ _ hi (Nat.le_of_lt_succ (mem_range.mp ha)),
    Int.cast_mul,Int.cast_natCast,coeff₂,mul_inv_rev]
  field_simp

private lemma mean_eval (c : ℕ → ℕ → ℝ) (ht : 0 < t) (hr : r ∈ Icc 0 t) :
    let hs := Transform.unit_div ht hr
    (bernstein dr (r/t) hs.1 hs.2).mean (fun i =>
      ∑ j ∈ range (dz+1), (∑ a ∈ range (dr+1), c a j * Transform.control dr 0 t i a) * z^j) =
      Transform.eval dr dz c r z := by
  let hs := Transform.unit_div ht hr
  let w := bernstein dr (r/t) hs.1 hs.2
  have hm (a : ℕ) (ha : a ∈ range (dr+1)) :
      ∑ i, w.val i * Transform.control dr 0 t i a = r^a := by
    have h := Transform.mean_control 0 t (Nat.le_of_lt_succ (mem_range.mp ha)) hs
    rw [mul_zero,zero_add,div_mul_cancel₀ _ ht.ne'] at h
    exact h
  change w.mean _ = _
  simp only [Weights.mean,mul_sum,sum_mul,Transform.eval]
  rw [sum_comm,sum_comm (s := range (dr+1))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← hm a ha,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- Reusable version for any positive upper endpoint and certified radial basis. -/
theorem check_sound (hB : B.Valid dr 0 t) (ht : 0 < t)
    (hs : check B dz den num scale p = true) (hr : r ∈ Icc 0 t) (hz : z ∈ Icc (-1:ℝ) 1) :
    |Transform.eval dr dz (coeff₂ den p) r z| ≤ (num:ℝ)/scale := by
  rw [check,Bool.and_eq_true] at hs
  obtain ⟨hd,hh⟩ := of_decide_eq_true hs.1
  have hden : 0 < den*(B.den:ℤ) := mul_pos hd (by exact_mod_cast hB.pos)
  rw [← mean_eval _ ht hr]
  let hu := Transform.unit_div ht hr
  let w := bernstein dr (r/t) hu.1 hu.2
  refine (Weights.abs_mean_le _ _).trans ((w.mean_mono ?_).trans (w.mean_const _).le)
  intro i
  have hi : i.val < B.rows.length := by rw [hB.length]; exact i.isLt
  have hm : B.rows[i.val]?.getD [] ∈ B.rows := by
    rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have h := line_eval hden hh (List.all_eq_true.mp hs.2 _ hm) hz
  simp only [entry hB i] at h
  exact h

theorem sound (hs : scan dr dz den num scale p = true)
    (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    |Transform.eval dr dz (coeff₂ den p) r z| ≤ (num:ℝ)/scale := by
  have h : (Basis.matrix dr 0 233 100).Valid dr 0 2.33 := by
    simpa [show (2.33:ℝ) = 233/100 by norm_num] using
      Basis.matrix_valid dr 0 233 (by decide : 0 < 100)
  exact check_sound h (by norm_num) hs hr hz

end SphericalCovering.AngularLoss.AngularRoot.Cell.FamilyBox
