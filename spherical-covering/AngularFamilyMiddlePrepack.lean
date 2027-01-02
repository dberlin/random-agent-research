module

public import AngularFamilyMiddleScan

/-! Check rectangular blocks of radial rows separately. The packed integers
are witnesses, not an alternative coefficient source: every signed digit
comes from the original parameter layers. The scan only uses these witnesses
after rewriting both matrix arguments by the certified equalities. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid.Prepack
open IntegerMatrix

def height (p : Powers) (n : ℕ) := p.all (fun r => decide (r.length = n))

/-- All input planes have the same radial cuts. Short spatial rows still
use the zero padding in `Pack.merge`. -/
def Verified (p : Powers) (w : Plane) : Prop :=
  Pack.small p = true ∧ Pack.pack p = w ∧ height p w.length = true

def append (p q : Powers) := List.zipWith (· ++ ·) p q

private lemma combine_nil (a : Plane) : Pack.combine a [] = a := by cases a <;> rfl

private lemma combine_size (a b : Plane) (h : a.length = b.length) :
    (Pack.combine a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Pack.combine]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => rw [Pack.combine,List.length_cons,List.length_cons,ih b (by simpa using h)]

private lemma combine_append (a b c d : Plane) (h : a.length = b.length) :
    Pack.combine (a ++ c) (b ++ d) = Pack.combine a b ++ Pack.combine c d := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      rw [List.cons_append,List.cons_append,Pack.combine,Pack.combine,List.cons_append]
      exact congrArg (_ :: ·) (ih b (by simpa using h))

private lemma uniform (a : Plane) (p : Powers) {n : ℕ} (h : height (a::p) n) :
    (Pack.pack (a::p)).length = n := by
  induction p generalizing a with
  | nil =>
    rw [Pack.pack,Pack.pack,combine_nil]
    simpa [height] using h
  | cons b p ih =>
    have ha : a.length = n ∧ height (b::p) n := by simpa only [height,List.all_cons,
      Bool.and_eq_true,decide_eq_true_eq] using h
    rw [Pack.pack,combine_size _ _ (ha.1.trans (ih b ha.2).symm),ha.1]

private lemma pack_append {p q : Powers} {n : ℕ} (hh : height p n) (hl : p.length = q.length) :
    Pack.pack (append p q) = Pack.pack p ++ Pack.pack q := by
  induction p generalizing q with
  | nil => cases q <;> first | rfl | simp at hl
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      have ha : a.length = n ∧ height p n := by simpa only [height,List.all_cons,
        Bool.and_eq_true,decide_eq_true_eq] using hh
      have hl' : p.length = q.length := by simpa using hl
      rw [append,List.zipWith_cons_cons,Pack.pack,Pack.pack,Pack.pack]
      change Pack.combine (a ++ b) (Pack.pack (append p q)) = _
      rw [ih ha.2 hl']
      cases p with
      | nil =>
        cases q with
        | nil => simp only [Pack.pack,List.append_nil,combine_nil]
        | cons => simp at hl'
      | cons c p => exact combine_append _ _ _ _ (ha.1.trans (uniform c p ha.2).symm)

private lemma small_append {p q : Powers} (hp : Pack.small p) (hq : Pack.small q) :
    Pack.small (append p q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      simp only [Pack.small,List.all_cons,Bool.and_eq_true] at hp hq
      have h := ih hp.2 hq.2
      simpa only [Pack.small,append,List.zipWith_cons_cons,List.all_cons,List.all_append,
        Bool.and_eq_true] using And.intro (And.intro hp.1 hq.1) h

private lemma height_append {p q : Powers} {m n : ℕ} (hp : height p m) (hq : height q n) :
    height (append p q) (m+n) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      simp only [height,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp hq
      have h := ih hp.2 hq.2
      simpa only [height,append,List.zipWith_cons_cons,List.all_cons,Bool.and_eq_true,
        decide_eq_true_eq,List.length_append,hp.1,hq.1,true_and] using h

variable {p q d e : Powers} {v w D E : Plane}

/-- A block boundary is shared across all z powers; the equal layer count
prevents the zip from silently dropping polynomial coefficients. -/
theorem Verified.join (hp : Verified p v) (hq : Verified q w) (hl : p.length = q.length) :
    Verified (append p q) (v ++ w) := by
  refine ⟨small_append hp.1 hq.1,?_,?_⟩
  · rw [pack_append hp.2.2 hl,hp.2.1,hq.2.1]
  rw [List.length_append]
  exact height_append hp.2.2 hq.2.2

/-- As in `Mid.batch`, share the scalar transforms across the selected rows.
The parameter digit counts are the lengths of the *original* source lists. -/
def scan (dr dx nd ne : ℕ) (D E : Plane) (n pos neg : List ℤ) (b : Chart) (first count : ℕ) :=
  let R := b.radial dr
  let X := b.spatial dx
  let W := apply₁ R X (if b = .positive then pos else neg)
  let N := apply₁ R X n
  let s := IntegerMatrix.scale R X (2^64)
  ((R.rows.drop first).take count).all (scanRow X dx nd ne s D E W N)

theorem scan_sound {dr dx first count : ℕ} {n pos neg : List ℤ} {b : Chart}
    (hd : Verified d D) (he : Verified e E)
    (hs : Pack.safe (b.radial dr) (b.spatial dx) dr dx)
    (h : scan dr dx d.length e.length D E n pos neg b first count) :
    Slice dr dx d e n pos neg b first count := by
  apply Mid.scan_sound hd.1 he.1 hs
  unfold Mid.scan batch
  rw [hd.2.1,he.2.1]
  exact h

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid.Prepack
