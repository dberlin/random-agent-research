module
public import Plane
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CutSeparators
open scoped Classical

variable {α : Type}

def tally (L : List α) (P : α → Prop) : ℕ := (L.filter fun x => decide (P x)).length

@[simp] theorem tally_append (L R : List α) (P : α → Prop) :
    tally (L ++ R) P = tally L P + tally R P := by simp [tally]

theorem tally_cover (L : List α) (P A B : α → Prop)
    (h : ∀ x, P x → A x ∨ B x) : tally L P ≤ tally L A + tally L B := by
  induction L with
  | nil => simp [tally]
  | cons x L ih =>
    have hx := h x
    unfold tally at *
    by_cases p : P x <;> by_cases a : A x <;> by_cases b : B x <;>
      simp [p, a, b] at hx ⊢ <;> omega

private theorem median (L : List α) (v : α → ℝ) :
    ∃ m : ℝ, L.length ≤ 2 * tally L (fun x => v x ≤ m) ∧
      L.length ≤ 2 * tally L (fun x => m ≤ v x) := by
  cases L with
  | nil => exact ⟨0, le_rfl, le_rfl⟩
  | cons x xs =>
    let L := x :: xs
    let good := fun m => L.length ≤ 2 * tally L (fun y => v y ≤ m)
    let F := L.toFinset
    have ne : F.Nonempty := ⟨x, by simp [F, L]⟩
    obtain ⟨b, hmem, hb⟩ := F.exists_max_image v ne
    have bg : good (v b) := by
      have hh : (L.filter fun y => decide (v y ≤ v b)) = L :=
        List.filter_eq_self.mpr fun y hy => decide_eq_true (hb y (by simpa [F] using hy))
      unfold good tally; rw [hh]; omega
    have ng : (F.filter fun y => good (v y)).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨hmem, bg⟩⟩
    obtain ⟨a, ha, amin⟩ := Finset.exists_min_image _ v ng
    refine ⟨v a, (Finset.mem_filter.mp ha).2, ?_⟩
    change L.length ≤ _ * tally L _
    by_contra hn
    have ng' : (F.filter fun y => v y < v a).Nonempty := by
      by_contra he
      have h1 : (L.filter fun y => decide (v a ≤ v y)) = L := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact decide_eq_true (le_of_not_gt fun h => he ⟨y, Finset.mem_filter.mpr
          ⟨by simpa [F] using hy, h⟩⟩)
      unfold tally at hn; rw [h1] at hn; omega
    obtain ⟨z, hz, hz'⟩ := Finset.exists_max_image _ v ng'
    have cov : L.length ≤ tally L (fun y => v y ≤ v z) + tally L (fun y => v a ≤ v y) := by
      have h := tally_cover L (fun y => y ∈ F) (fun y => v y ≤ v z) (fun y => v a ≤ v y)
        (fun y hy => or_iff_not_imp_right.mpr fun h => hz' y
          (Finset.mem_filter.mpr ⟨hy, lt_of_not_ge h⟩))
      have e : tally L (fun y => y ∈ F) = L.length := by
        unfold tally
        apply congrArg List.length
        apply List.filter_eq_self.mpr
        intro y hy
        simp [F,hy]
      rwa [e] at h
    have gz : good (v z) := by unfold good; omega
    exact (Finset.mem_filter.mp hz).2.not_ge (amin z
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, gz⟩))

private theorem halves (L : List α) (v : α → ℝ) :
    ∃ A B : List α, A.Sublist L ∧ B.Sublist L ∧ L.length ≤ 2*A.length ∧
      L.length ≤ 2*B.length ∧ ∀ x ∈ A, ∀ y ∈ B, v x ≤ v y := by
  obtain ⟨m, h, k⟩ := median L v
  refine ⟨L.filter (fun x => decide (v x ≤ m)), L.filter (fun x => decide (m ≤ v x)),
    List.filter_sublist, List.filter_sublist, h, k, ?_⟩
  intro x hx y hy
  exact le_trans (of_decide_eq_true (List.mem_filter.mp hx).2)
    (of_decide_eq_true (List.mem_filter.mp hy).2)

def Fixed (Q : List Point) (f : Aff) : Prop :=
  (∀ x ∈ Q, f.eval x ≤ 0) ∨ (∀ x ∈ Q, 0 < f.eval x)

private theorem separates (A B : List Point) (f : Aff)
    (h : ∀ x ∈ A, ∀ y ∈ B, f.eval x ≤ f.eval y) : Fixed A f ∨ Fixed B f := by
  by_cases ha : ∀ x ∈ A, f.eval x ≤ 0
  · exact Or.inl (Or.inl ha)
  push Not at ha
  obtain ⟨x, hx, pos⟩ := ha
  exact Or.inr (Or.inr fun y hy => pos.trans_le (h x hx y hy))

private def slope (f : Aff) := -f.a / f.b
private def tilt (s : ℝ) (p : Point) := p.2 - s*p.1

private theorem ordered (A B : List Point) (s : ℝ) (f : Aff)
    (h : ∀ x ∈ A, ∀ y ∈ B, x.1 ≤ y.1)
    (k : (slope f ≤ s ∧ ∀ x ∈ A, ∀ y ∈ B, tilt s x ≤ tilt s y) ∨
         (s ≤ slope f ∧ ∀ x ∈ A, ∀ y ∈ B, tilt s y ≤ tilt s x)) :
    Fixed A f ∨ Fixed B f := by
  have hh : (∀ x ∈ A, ∀ y ∈ B, f.eval x ≤ f.eval y) ∨
      (∀ x ∈ A, ∀ y ∈ B, f.eval y ≤ f.eval x) := by
    by_cases hb : f.b = 0
    · rcases le_total 0 f.a with ha | ha
      · left; intro x hx y hy; simpa [Aff.eval, hb] using
          (add_le_add_left (mul_le_mul_of_nonneg_left (h x hx y hy) ha) f.c)
      · right; intro x hx y hy; simpa [Aff.eval, hb] using
          (add_le_add_left (mul_le_mul_of_nonpos_left (h x hx y hy) ha) f.c)
    have eq (p : Point) : f.eval p = f.b * tilt (slope f) p + f.c := by
      unfold Aff.eval tilt slope; field_simp; ring
    have hc : (∀ x ∈ A, ∀ y ∈ B, tilt (slope f) x ≤ tilt (slope f) y) ∨
        (∀ x ∈ A, ∀ y ∈ B, tilt (slope f) y ≤ tilt (slope f) x) := by
      rcases k with ⟨u, v⟩ | ⟨u, v⟩
      · left; intro x hx y hy; unfold tilt at *
        linarith only [v x hx y hy, mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (h x hx y hy))]
      · right; intro x hx y hy; unfold tilt at *
        linarith only [v x hx y hy, mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (h x hx y hy))]
    simp only [eq]
    rcases hc with hc | hc <;> rcases le_total 0 f.b with u | u
    · left; exact fun x hx y hy => add_le_add_left (mul_le_mul_of_nonneg_left (hc x hx y hy) u) _
    · right; exact fun x hx y hy => add_le_add_left (mul_le_mul_of_nonpos_left (hc x hx y hy) u) _
    · right; exact fun x hx y hy => add_le_add_left (mul_le_mul_of_nonneg_left (hc x hx y hy) u) _
    · left; exact fun x hx y hy => add_le_add_left (mul_le_mul_of_nonpos_left (hc x hx y hy) u) _
  exact hh.elim (separates A B f) fun u => (separates B A f (fun y hy x hx => u x hx y hy)).symm

/-- A quarter of the queries fix at least a quarter of the comparisons,
    with repetitions counting as weights. -/
theorem quarter (Q : List Point) (F : List Aff) :
    ∃ T : List Point, T.Sublist Q ∧ Q.length ≤ 4*T.length ∧ F.length ≤ 4*tally F (Fixed T) := by
  obtain ⟨s, lo, hi⟩ := median F slope
  obtain ⟨L,R,hL,hR,nL,nR,lr⟩ := halves Q Prod.fst
  obtain ⟨a,la,ha⟩ := median L (tilt s)
  obtain ⟨b,lb,hb⟩ := median R (tilt s)
  suffices ∃ A B : List Point, A.Sublist L ∧ B.Sublist R ∧ L.length ≤ 2*A.length ∧
      R.length ≤ 2*B.length ∧ F.length ≤ 2*(tally F (Fixed A) + tally F (Fixed B)) by
    obtain ⟨A,B,al,br,na,nb,hu⟩ := this
    rcases le_total (tally F (Fixed A)) (tally F (Fixed B)) with v | v
    · exact ⟨B, br.trans hR, by omega, by omega⟩
    · exact ⟨A, al.trans hL, by omega, by omega⟩
  rcases le_total a b with ab | ba
  · let A := L.filter fun x => decide (tilt s x ≤ a)
    let B := R.filter fun y => decide (b ≤ tilt s y)
    refine ⟨A,B,List.filter_sublist,List.filter_sublist,la,hb,lo.trans (Nat.mul_le_mul_left 2
      (tally_cover _ _ _ _ ?_))⟩
    intro f hf
    apply ordered A B s f (fun x hx y hy => lr x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
    exact Or.inl ⟨hf, fun _ hx _ hy => le_trans (of_decide_eq_true (List.mem_filter.mp hx).2)
      (ab.trans (of_decide_eq_true (List.mem_filter.mp hy).2))⟩
  · let A := L.filter fun x => decide (a ≤ tilt s x)
    let B := R.filter fun y => decide (tilt s y ≤ b)
    refine ⟨A,B,List.filter_sublist,List.filter_sublist,ha,lb,hi.trans (Nat.mul_le_mul_left 2
      (tally_cover _ _ _ _ ?_))⟩
    intro f hf
    apply ordered A B s f (fun x hx y hy => lr x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
    exact Or.inr ⟨hf, fun _ hx _ hy => le_trans (of_decide_eq_true (List.mem_filter.mp hy).2)
      (ba.trans (of_decide_eq_true (List.mem_filter.mp hx).2))⟩
end CutSeparators
