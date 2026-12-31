module

public import QueryFourier
public import LinearGreedy

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open ProductLaw Finset
open scoped Classical
variable {I K R : Type} [Fintype K]

/-- Each row of H is a parity test; signs follow CubeDegree's convention. -/
def syndrome (H : K → R → Bool) (x : Cube K) : Cube R :=
  fun j => decide (walsh (univ.filter fun a => H a j = false) x = 1)

def combination (H : K → R → Bool) (v : Finset R) :=
  univ.filter fun a => (∏ j ∈ v, sgn (H a j)) = -1

lemma entry (H : K → R → Bool) (x : Cube K) (j : R) :
    bit j (syndrome H x) = ∏ a, if H a j = false then bit a x else 1 := by
  rw [← prod_filter]
  let v := univ.filter fun a => H a j = false
  change sgn (decide (walsh v x = 1)) = walsh v x
  rcases sq_eq_one_iff.mp (walsh_sq v x) with g|g <;> norm_num [g,sgn]

private lemma slot (v : Finset R) (u : Cube R) (b : Bool) :
    (∏ j ∈ v, if u j = false then sgn b else 1) =
      if (∏ j ∈ v, sgn (u j)) = -1 then sgn b else 1 := by
  cases b
  · have e (j) : (if u j = false then sgn false else 1) = sgn (u j) := by
      cases h : u j <;> simp [sgn]
    simp only [e]
    change walsh v u = if walsh v u = -1 then sgn false else 1
    rcases sq_eq_one_iff.mp (walsh_sq v u) with g|g <;> norm_num [g,sgn]
  · simp [sgn]

lemma pull (H : K → R → Bool) (e : K ↪ I) (v : Finset R) (x : Cube I) :
    walsh v (syndrome H (x ∘ e)) = walsh ((combination H v).map e) x := by
  unfold walsh
  simp only [entry]
  rw [prod_comm,prod_map,combination,prod_filter]
  exact prod_congr rfl fun a _ => slot v (H a) (x (e a))

def Distance (H : K → R → Bool) := ∀ v : Finset R, v.Nonempty →
  Fintype.card K / 4 ≤ (combination H v).card

lemma choose_matrix (k r : ℕ) (fit : 128*r ≤ k) (hd : 4 ∣ k) (pos : 0 < k) :
    ∃ H : Fin k → Fin r → Bool, Distance H := by
  exact Secret.Linear.exists_greedy_columns (Fin r) (Fin k)
    (by simpa only [Fintype.card_fin] using fit) (by simpa only [Fintype.card_fin] using hd)
    (by simpa only [Fintype.card_fin] using pos)

end PartialComposition.Quantum.Comparison
