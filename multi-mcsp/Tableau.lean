module

public import Model
public import RepairNP

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical
open SignedRepair (Machine Word clock Poly)

/-- The matrix need not be symmetric. A failed test in either direction
    contributes the same unordered conflict, counted only once. -/
def conflicts {n : ℕ} (g : SignedRepair.Graph n) : Finset (Finset (Fin n)) :=
  ((univ ×ˢ univ).filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ g p.1 p.2 = false).image
    fun p => {p.1, p.2}

variable {n : ℕ} (g : SignedRepair.Graph n)

theorem conflicts_graph : Graph (conflicts g) := by
  intro e he
  obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp he
  have hij : i ≠ j := (mem_filter.mp h).2.1
  simp [hij]

theorem conflicts_size : (conflicts g).card ≤ n * n := by
  unfold conflicts
  exact card_image_le.trans ((card_filter_le ..).trans (by simp))

theorem cover_iff_clique {k : ℕ} (hk : k ≤ n) :
    (∃ C, Cover (conflicts g) C ∧ C.card ≤ n - k) ↔ SignedRepair.Clique g k := by
  constructor
  · rintro ⟨C,hC,hk'⟩
    refine ⟨Cᶜ, ?_, ?_⟩
    · rw [card_compl, Fintype.card_fin]; omega
    intro i hi j hj ne
    by_contra hf
    have mem : ({i,j} : Finset _) ∈ conflicts g :=
      mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨by simp, ne, Bool.eq_false_iff.mpr hf⟩, rfl⟩
    obtain ⟨v,hv,h⟩ := hC _ mem
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_compl.mp hi h
    · exact mem_compl.mp hj h
  · rintro ⟨T,ht,cl⟩
    refine ⟨Tᶜ, ?_, by rw [card_compl, Fintype.card_fin]; omega⟩
    intro e he
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp he
    by_cases hi : i ∈ T
    · refine ⟨j, by simp, mem_compl.mpr fun hj => ?_⟩
      exact Bool.false_ne_true ((mem_filter.mp h).2.2.symm.trans
        (cl i hi j hj (mem_filter.mp h).2.1))
    · exact ⟨i, by simp, mem_compl.mpr hi⟩

/-- One vertex per possible (position,tile) at the fixed polynomial clock. -/
def order (s a d n : ℕ) := Machine.vertices s a (clock d n)

def need (d n : ℕ) := (clock d n + 1) * (clock d n + 1)

def graphOf {s a : ℕ} (M : Machine s a) (d : ℕ) (w : Word n) :=
  conflicts (M.matrix w (clock d n))

theorem order_poly (s a d : ℕ) : Poly (order s a d) := by
  have t := ((Poly.arg.add (.const 2)).pow (d+1)).add (.const 1)
  exact (t.mul t).mul (((Poly.const (s+1)).mul
    (t.mul (.const ((a+3)*(a+3))))).mul (.const (a+3)))

theorem order_bounds (s a d n : ℕ) : 2 ≤ need d n ∧ need d n ≤ order s a d n := by
  have hp : 0 < clock d n := by unfold clock; positivity
  constructor
  · unfold need
    exact (show 2 ≤ clock d n + 1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  · unfold order Machine.vertices need
    exact Nat.le_mul_of_pos_right _ (by positivity)

theorem machine_cover {s a : ℕ} (M : Machine s a) (d : ℕ) (w : Word n) :
    (∃ C, Cover (graphOf M d w) C ∧ C.card ≤ order s a d n - need d n) ↔
      M.Accepts w (clock d n) := by
  have ht : 2 ≤ clock d n := (show 2 ≤ n+2 by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero d) _)
  exact (cover_iff_clique _ (order_bounds s a d n).2).trans (M.tableau w ht)

end
end Multi
