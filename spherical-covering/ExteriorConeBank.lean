module

public import ExteriorLaurentSource
public import ExteriorConePlaneSource
public import ExteriorConeProjectionBound
public import ExteriorConePlaneRows

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Finset Cone

/-- All strips use the same normalized homogeneous rows. The outer list
starts at order one; each inner list starts at radius exponent zero. -/
structure Bank where
  M : Sample
  G : Sample
  Q : List (List Sample)
  Y : List (List Sample)

namespace Bank

def read (rows : List (List Sample)) (s w m j : ℕ) : Laurent s w :=
  if m = 0 then 0 else
  match (rows[m-1]?.getD [])[j]? with
  | none => 0
  | some a => a.plane s w

def q (d : Bank) (s w : ℕ) := read d.Q s w
def y (d : Bank) (s w : ℕ) := read d.Y s w
def p (d : Bank) (s w : ℕ) := pPlane (d.M.plane s w) (d.q s w) (d.y s w)

def total (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => total f k + f k

lemma total_eq (f : ℕ → ℚ) (n : ℕ) : total f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def qCheck (d : Bank) (s w m : ℕ) : Bool :=
  decide (total (fun j => cost (qPlane (d.p s w) (d.q s w) m j)) (m+2) ≤ 1/10^14)

def yCheck (d : Bank) (s w k : ℕ) : Bool :=
  decide (total (fun j => cost (yPlane (d.p s w) (d.q s w) (d.y s w) k j)) (k+1) ≤ 1/10^14)

structure Valid (d : Bank) (s w : ℕ) : Prop where
  M : d.M.valid s w = true
  G : d.G.valid s w = true
  Q : ∀ r ∈ d.Q, r.all (Sample.valid s w) = true
  Y : ∀ r ∈ d.Y, r.all (Sample.valid s w) = true

structure Checked (d : Bank) (s w : ℕ) : Prop where
  source : d.Valid s w
  rowY : ∀ k ≤ 24, d.yCheck s w k = true
  rowQ : ∀ m < 24, d.qCheck s w m = true

variable {s w : ℕ} {d : Bank}

lemma sample_rep (u : ℂ) {v : Sample} (h : v.valid s w = true) :
    ∃ f, Rep u (v.plane s w) f := by
  obtain ⟨p,hp,he,hm⟩ := Plane.source_plane h
  have hModel : Ops.Models (v.plane s w).data p := ⟨hp,hm,he.symm⟩
  exact ⟨expansion (v.plane s w) p u,Nat.two_pow_pos 117,p,hModel,fun _ _ hy => expansion_eq hModel hy⟩

lemma read_rep (u : ℂ) {rows : List (List Sample)} (h : ∀ r ∈ rows, r.all (Sample.valid s w) = true)
    (m j : ℕ) : ∃ f, Rep u (read rows s w m j) f := by
  unfold read
  split
  · exact ⟨_,(Scalar.zero u).rep⟩
  split
  · exact ⟨_,(Scalar.zero u).rep⟩
  next a ha =>
    have hm := List.mem_of_getElem? ha
    have hr : (rows[m-1]?.getD []).all (Sample.valid s w) = true := by
      cases hrow : rows[m-1]? with
      | none => rfl
      | some r => exact h _ (List.mem_of_getElem? hrow)
    exact sample_rep u (List.all_eq_true.mp hr a hm)

/-- Hold one choice of decoded scalar polynomials for the entire physical
interval. No row checks are performed by evaluating at sampled points. -/
structure Decodes (d : Bank) (s w : ℕ) (u : ℂ) where
  M : ℝ → ℝ
  G : ℝ → ℝ
  Q : ℕ → ℕ → ℝ → ℝ
  Y : ℕ → ℕ → ℝ → ℝ
  mass : Rep u (d.M.plane s w) M
  guide : Rep u (d.G.plane s w) G
  q : ∀ m j, Rep u (d.q s w m j) (Q m j)
  y : ∀ m j, Rep u (d.y s w m j) (Y m j)

noncomputable def Valid.decode (h : d.Valid s w) (u : ℂ) : Decodes d s w u :=
  ⟨(sample_rep u h.M).choose,(sample_rep u h.G).choose,
   fun i j => (read_rep u h.Q i j).choose,fun i j => (read_rep u h.Y i j).choose,
   (sample_rep u h.M).choose_spec,(sample_rep u h.G).choose_spec,
   fun i j => (read_rep u h.Q i j).choose_spec,fun i j => (read_rep u h.Y i j).choose_spec⟩

end Bank
end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
