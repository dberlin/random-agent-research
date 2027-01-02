module

public import ChartPartition

@[expose] public section
namespace SphericalCovering.ChartWindowProof
open ChartPartition

variable {n i j k : ℕ} {a b l u : ℝ}

/-- A checked subdivision can be cropped without changing any cell proof. -/
theorem crop (h : Checked n a b) (hl : a ≤ l) (hu : u ≤ b) : Checked n l u := by
  induction h generalizing l u with
  | whole c left right => exact .whole c (left.trans hl) (hu.trans right)
  | @split a m b _ _ left right =>
    rcases le_total u m with h|h
    · exact left hl h
    rcases le_total m l with g|g
    · exact right g hu
    exact .split (left hl (le_refl m)) (right le_rfl hu)

/-- A contiguous half-open part of the high table. -/
def Panels (n i j : ℕ) : Prop :=
  ∀ t ∈ Set.Ico i j, let l := max (start n) (edge n t)
                     let u := min (stop n) (edge n (t+1))
                     l < u → Checked n l u

theorem Panels.join (x : Panels n i j) (y : Panels n j k) : Panels n i k := by
  intro t ht
  rcases lt_or_ge t j with h|h
  · exact x t ⟨ht.1,h⟩
  exact y t ⟨h,ht.2⟩

theorem Panels.of_checked (hn : 1 ≤ n) (h : Checked n a b)
    (ha : a ≤ max (start n) (edge n i)) (hb : min (stop n) (edge n j) ≤ b) : Panels n i j := by
  have mono : Monotone (edge n) := by
    intro p q hp
    unfold edge
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    gcongr
  intro t ht _ _ _
  exact crop h (ha.trans (max_le_max_left _ (mono ht.1)))
    ((min_le_min_left _ (mono ht.2)).trans hb)

theorem Panels.table (h : Panels n 12 86) : Table n := h

end SphericalCovering.ChartWindowProof
