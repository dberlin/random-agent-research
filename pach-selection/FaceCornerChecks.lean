module

public import FaceCornerPrefix

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

/-- Each row checks its own derivative bands. Subdivide the row at ten
columns to keep evaluation independent of the continuous proof. -/
def decade (i k : ℕ) := (List.range 10).all (fun j => slopeCell i (10*k+j))

def row (i : ℕ) := (List.range 10).all (decade i)

lemma slope_of_rows (h : ∀ i < 20, row i = true) : SlopeTest := by
  apply slope_checked
  intro i hi j hj
  have hv : decade i (j/10) = true := List.all_eq_true.mp (h i hi) _ (List.mem_range.mpr (by omega))
  have he : slopeCell i (10*(j/10)+j%10) = true := List.all_eq_true.mp hv (j%10) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at he

/-- Lower-bound summaries compose monotonically: an exact checker may
round a total or a minimum down before exporting it. -/
def Lower (s : Summary) (t m : ℤ) : Prop := s.valid = true ∧ t ≤ s.total ∧ m ≤ s.least

lemma lower_join {a b : Summary} {x y p q : ℤ} (ha : Lower a x p) (hb : Lower b y q) :
    Lower (join a b) (x+y) (min p (x+q)) :=
  ⟨by change (a.valid && b.valid) = true; rw [Bool.and_eq_true]; exact ⟨ha.1,hb.1⟩,
    add_le_add ha.2.1 hb.2.1,
    min_le_min ha.2.2 (add_le_add ha.2.1 hb.2.2)⟩

lemma endpoint_grid {x p : ℤ} (rows : ∀ i < 20, row i = true) (summary : Lower (block 10 0) x p)
    (hp : 0 < p) : Grid 1024 (fun i => (coefficient i:ℝ)/1000000) :=
  grid_of_blocks (slope_of_rows rows) summary.1 (hp.trans_le summary.2.2)

end PachSelection.Orthant.Disphenoid.Band
