module

public import AngularRootTensor

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerScan
open BernsteinCone

/-- The weight and retained mass are constant in the T direction. Prepare
these columns once, including the square in the price test. -/
def column (den w n : ℤ) : ℤ × ℤ :=
  let z := 1000000 * |n| + den
  (1000000 * w - den, 7*z*z)

def entry (den d e : ℤ) (c : ℤ × ℤ) : Bool :=
  let u := 1000000*d - den
  let a := 1000000*|e| + den
  let prod := u*c.1
  decide (0 < u ∧ 0 < c.1 ∧ c.2 < 500*prod ∧ 100*a*a < 18*prod)

def line (den : ℤ) : ℕ → List ℤ → List ℤ → List (ℤ × ℤ) → Bool
  | 0, _, _, _ => true
  | k+1, d::ds, e::es, c::cs => entry den d e c && line den k ds es cs
  | _, _, _, _ => false

def rows (den : ℤ) (width : ℕ) (cols : List (ℤ × ℤ)) :
    ℕ → List (List ℤ) → List (List ℤ) → Bool
  | 0, _, _ => true
  | k+1, d::ds, e::es => line den width d e cols && rows den width cols k ds es
  | _, _, _ => false

/-- Check the complete `(dt+1) × (dx+1)` rectangle, failing on a short row
or missing channel. All four inputs use the same integer denominator;
W and N already include the constant T lift. No indexing in the scan. -/
def scan (dt dx : ℕ) (den : ℤ) (D E : List (List ℤ)) (W N : List ℤ) : Bool :=
  rows den (dx+1) (List.zipWith (column den) W N) (dt+1) D E

variable {den : ℤ} {dt dx i j : ℕ} {D E : List (List ℤ)} {W N : List ℤ}

private lemma homogeneous {u v z a : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hz : 7*z*z < 500*(u*v)) (ha : 100*a*a < 18*(u*v)) {s : ℝ} (hs : 0 < s) :
    Cone 7 500 18 (u/s) (v/s) (z/s) (a/s) := by
  refine ⟨div_pos (by exact_mod_cast hu) hs,div_pos (by exact_mod_cast hv) hs,?_,?_⟩
  · have h : 7*(z:ℝ)*z < 500*((u:ℝ)*v) := by exact_mod_cast hz
    field_simp
    linarith only [h]
  have h : 100*(a:ℝ)*a < 18*((u:ℝ)*v) := by exact_mod_cast ha
  field_simp
  linarith only [h]

private lemma entry_sound {d e w n : ℤ} (hden : 0 < den)
    (h : entry den d e (column den w n) = true) :
    Cone 7 500 18 ((d:ℝ)/den-1e-6) ((w:ℝ)/den-1e-6)
      (|(n:ℝ)/den|+1e-6) (|(e:ℝ)/den|+1e-6) := by
  have hp : 0 < (den:ℝ) := by exact_mod_cast hden
  have lo (t : ℤ) : (t:ℝ)/den-1e-6 = ((1000000*t-den:ℤ):ℝ)/(1000000*den) := by
    push_cast
    field_simp
    ring
  have hi (t : ℤ) : |(t:ℝ)/den|+1e-6 = ((1000000*|t|+den:ℤ):ℝ)/(1000000*den) := by
    rw [abs_div,abs_of_pos hp]
    push_cast
    field_simp
    ring
  simp only [entry,column] at h
  have h := of_decide_eq_true h
  rw [lo,lo,hi,hi]
  exact homogeneous h.1 h.2.1 h.2.2.1 h.2.2.2 (by positivity)

private lemma line_at {k : ℕ} {d e : List ℤ}
    (h : line den k d e (List.zipWith (column den) W N) = true) (hj : j < k) :
    entry den (d[j]?.getD 0) (e[j]?.getD 0) (column den (W[j]?.getD 0) (N[j]?.getD 0)) = true := by
  induction k generalizing d e W N j with
  | zero => omega
  | succ k ih =>
    cases d with
    | nil => simp [line] at h
    | cons d ds =>
      cases e with
      | nil => simp [line] at h
      | cons e es =>
        cases W with
        | nil => simp [line] at h
        | cons w ws =>
          cases N with
          | nil => simp [line] at h
          | cons n ns =>
            rw [List.zipWith_cons_cons,line,Bool.and_eq_true] at h
            cases j with
            | zero => exact h.1
            | succ j =>
              have ht := ih h.2 (Nat.lt_of_succ_lt_succ hj)
              exact ht

private lemma rows_at {k width : ℕ} {cols : List (ℤ × ℤ)}
    (h : rows den width cols k D E = true) (hi : i < k) :
    line den width (D[i]?.getD []) (E[i]?.getD []) cols = true := by
  induction k generalizing D E i with
  | zero => omega
  | succ k ih =>
    cases D with
    | nil => simp [rows] at h
    | cons d ds =>
      cases E with
      | nil => simp [rows] at h
      | cons e es =>
        rw [rows,Bool.and_eq_true] at h
        cases i with
        | zero => exact h.1
        | succ i =>
          have ht := ih h.2 (Nat.lt_of_succ_lt_succ hi)
          exact ht

theorem sound (hden : 0 < den) (hscan : scan dt dx den D E W N = true) (hi : i ≤ dt) (hj : j ≤ dx) :
    Cone 7 500 18
      ((((D[i]?.getD [])[j]?.getD 0 : ℤ) : ℝ)/den-1e-6)
      (((W[j]?.getD 0 : ℤ) : ℝ)/den-1e-6)
      (|((N[j]?.getD 0 : ℤ) : ℝ)/den|+1e-6)
      (|(((E[i]?.getD [])[j]?.getD 0 : ℤ) : ℝ)/den|+1e-6) :=
  entry_sound hden (line_at (rows_at (k := dt+1) (width := dx+1) hscan (Nat.lt_succ_of_le hi))
    (Nat.lt_succ_of_le hj))

/-- Transfer an integer replay to the real tensor controls. -/
theorem checked {a : Tables dt dx} {b : Box} (hden : 0 < den)
    (hscan : scan dt dx den D E W N = true)
    (hd : ∀ p : Fin (dt+1) × Fin (dx+1), (((D[p.1.val]?.getD [])[p.2.val]?.getD 0 : ℤ) : ℝ)/den =
      Transform.controls dt dx b.top b.lo b.hi a.d p)
    (he : ∀ p : Fin (dt+1) × Fin (dx+1), (((E[p.1.val]?.getD [])[p.2.val]?.getD 0 : ℤ) : ℝ)/den =
      Transform.controls dt dx b.top b.lo b.hi a.e p)
    (hw : ∀ p : Fin (dt+1) × Fin (dx+1), ((W[p.2.val]?.getD 0 : ℤ) : ℝ)/den =
      Transform.controls dt dx b.top b.lo b.hi (a.v b) p)
    (hn : ∀ p : Fin (dt+1) × Fin (dx+1), ((N[p.2.val]?.getD 0 : ℤ) : ℝ)/den =
      Transform.controls dt dx b.top b.lo b.hi a.z p) : a.Checked b := by
  intro p
  have h := sound hden hscan (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)
  rw [hd p,he p,hw p,hn p] at h
  exact h

end SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerScan
