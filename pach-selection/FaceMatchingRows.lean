module

public import FaceMatchingRational

@[expose] public section
namespace PachSelection.Orthant.Matching.Rational

def row (i : ℕ) := (List.range 13).all (cell i)

lemma row00 : row 0 = true := by decide +kernel
lemma row01 : row 1 = true := by decide +kernel
lemma row02 : row 2 = true := by decide +kernel
lemma row03 : row 3 = true := by decide +kernel
lemma row04 : row 4 = true := by decide +kernel
lemma row05 : row 5 = true := by decide +kernel
lemma row06 : row 6 = true := by decide +kernel
lemma row07 : row 7 = true := by decide +kernel
lemma row08 : row 8 = true := by decide +kernel
lemma row09 : row 9 = true := by decide +kernel
lemma row10 : row 10 = true := by decide +kernel
lemma row11 : row 11 = true := by decide +kernel
lemma row12 : row 12 = true := by decide +kernel
lemma row13 : row 13 = true := by decide +kernel
lemma row14 : row 14 = true := by decide +kernel
lemma row15 : row 15 = true := by decide +kernel
lemma row16 : row 16 = true := by decide +kernel
lemma row17 : row 17 = true := by decide +kernel
lemma row18 : row 18 = true := by decide +kernel

lemma table : Table := by
  apply table_of_cells
  intro i j hi hj
  have h : row i = true := by
    interval_cases i <;> simp only [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,
      row10,row11,row12,row13,row14,row15,row16,row17,row18]
  exact List.all_eq_true.mp h j (List.mem_range.mpr (by omega))

theorem negative_test : NegativeTest := negative_of_table table

end PachSelection.Orthant.Matching.Rational
