module

public import ExteriorConeRealize

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Set

/-- Rows L, H, C, B, H′, C′. Only the first entry of L is used. -/
def length (s : Strip) : ℕ → ℕ
  | 0 => 1
  | 1 | 2 | 3 => degree s + 1
  | _ => degree s

def modeData (s : Strip) (j i : ℕ) : CubicData :=
  cubicData s <| match j with
    | 0 => Lift.mode s 0 0
    | 1 => Lift.mode s 1 i
    | 2 => Lift.mode s (2+degree s) i
    | 3 => Lift.mode s (3+2*degree s) i
    | 4 => Lift.step s 1 i
    | _ => Lift.step s (2+degree s) i

structure Net where
  get : ℕ → ℕ → CubicData

def Net.Valid (s : Strip) (p : Net) : Prop :=
  ∀ j < 6, ∀ i < length s j, p.get j i = modeData s j i

namespace Snap

def sameRow (a b : CubicRow) : Bool :=
  a.a == b.a && a.b == b.b && a.c == b.c && a.d == b.d

def same (a b : CubicData) : Bool :=
  sameRow a.row₀ b.row₀ && sameRow a.row₁ b.row₁ && a.tail == b.tail

private lemma sameRow_eq {a b : CubicRow} : sameRow a b = true ↔ a = b := by
  cases a; cases b
  simp [sameRow,and_assoc]

lemma same_eq {a b : CubicData} : same a b = true ↔ a = b := by
  cases a; cases b
  simp [same,sameRow_eq,and_assoc]

/-- Euclidean division rounds negative numerators down as well. -/
def down (d x : ℤ) : ℚ := (((x * 10000000) / d : ℤ) : ℚ) / 10000000

def bounds (s : Strip) (k : ℕ) (c : CubicData) : ℚ × ℚ :=
  let h := enclose (count s) k (ys s) c
  let d := cubicScale (count s) * Lift.den s
  (down d h.1, -down d (-h.2))

end Snap

def netCheck (s : Strip) (j : ℕ) (p : Net) : Bool :=
  (List.range (length s j)).all fun i => Snap.same (p.get j i) (modeData s j i)

variable {s : Strip} {p : Net}

theorem net_valid (h : ∀ j < 6, netCheck s j p = true) : p.Valid s := by
  intro j hj i hi
  exact Snap.same_eq.mp (List.all_eq_true.mp (h j hj) i (List.mem_range.mpr hi))

/-- Reuse the certified low modes and tail across cells. Round only after the
cubic enclosure, before the two constant shifts are applied. -/
def Net.box (s : Strip) (k : ℕ) (p : Net) : Box :=
  let row := fun j i => Snap.bounds s k (p.get j i)
  { L := (row 0 0).1
    h := fun i => (row 1 i).1
    H := fun i => (row 1 i).2
    c := fun i => (row 2 i).1
    C := fun i => (row 2 i).2
    b := fun i => (row 3 i).1
    B := fun i => (row 3 i).2
    dh := fun i => (row 4 i).1
    dc := fun i => (row 5 i).1
    DC := fun i => (row 5 i).2 }

namespace Snap

private lemma down_le {d : ℤ} (hd : 0 < d) (x : ℤ) : down d x ≤ (x:ℚ)/d := by
  have h : 0 < (d:ℚ) := by exact_mod_cast hd
  rw [down,div_le_div_iff₀ (by norm_num : (0:ℚ) < 10000000) h]
  exact_mod_cast Int.ediv_mul_le (x*10000000) hd.ne'

private lemma outward (s : Strip) (k : ℕ) (f : ℕ → ℕ → ℤ) {c : CubicData}
    (hc : c = cubicData s f) :
    (bounds s k c).1 ≤ (Lift.bounds s k f).1 ∧ (Lift.bounds s k f).2 ≤ (bounds s k c).2 := by
  have hd : 0 < cubicScale (count s) * Lift.den s := by
    have := count_pos s
    have := Nat.factorial_pos (degree s)
    unfold cubicScale Lift.den Binary.scale
    positivity
  subst c
  refine ⟨down_le hd _,?_⟩
  have h := neg_le_neg (down_le hd (-(enclose (count s) k (ys s) (cubicData s f)).2))
  rw [Int.cast_neg,neg_div,neg_neg] at h
  exact h

private lemma shifted {v w : ℚ × ℚ} (h : v.1 ≤ w.1 ∧ w.2 ≤ v.2) (z : ℚ) {x : ℝ}
    (hx : x ∈ Icc ((w.1-z : ℚ):ℝ) ((w.2+z : ℚ):ℝ)) :
    x ∈ Icc ((v.1-z : ℚ):ℝ) ((v.2+z : ℚ):ℝ) :=
  Icc_subset_Icc (Rat.cast_le.mpr (sub_le_sub h.1 le_rfl))
    (Rat.cast_le.mpr (add_le_add h.2 le_rfl)) hx

end Snap

noncomputable section
variable {n k : ℕ} {K : ℝ} {φ : Fields}

def realize_net (hp : p.Valid s) (r : Realizes s n K φ (box s k)) :
    Realizes s n K φ (p.box s k) where
  H := r.H
  C := r.C
  B := r.B
  price := by
    have h := Snap.outward s k (Lift.mode s 0 0) (hp 0 (by decide) 0 Nat.zero_lt_one)
    exact (div_le_div_of_nonneg_right (Rat.cast_le.mpr h.1) (by norm_num : (0:ℝ) ≤ 3)).trans r.price
  hexact := r.hexact
  cexact := r.cexact
  bexact := r.bexact
  h := by
    intro i hi
    have h := Snap.outward s k (Lift.mode s 1 i) (hp 1 (by decide) i (Nat.lt_succ_of_le hi))
    exact Snap.shifted h (dhShift s) (r.h i hi)
  c := by
    intro i hi
    have h := Snap.outward s k (Lift.mode s (2+degree s) i)
      (hp 2 (by decide) i (Nat.lt_succ_of_le hi))
    exact Snap.shifted h (dcShift s) (r.c i hi)
  bnd := by
    intro i hi
    have h := Snap.outward s k (Lift.mode s (3+2*degree s) i)
      (hp 3 (by decide) i (Nat.lt_succ_of_le hi))
    exact Icc_subset_Icc (Rat.cast_le.mpr h.1) (Rat.cast_le.mpr h.2) (r.bnd i hi)
  dh := by
    intro i hi
    have h := Snap.outward s k (Lift.step s 1 i) (hp 4 (by decide) i hi)
    exact (Rat.cast_le.mpr h.1).trans (r.dh i hi)
  dc := by
    intro i hi
    have h := Snap.outward s k (Lift.step s (2+degree s) i) (hp 5 (by decide) i hi)
    exact Icc_subset_Icc (Rat.cast_le.mpr h.1) (Rat.cast_le.mpr h.2) (r.dc i hi)
  hd := r.hd
  cd := r.cd

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
