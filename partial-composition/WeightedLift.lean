module
public import WeightedLower
public import WeightedPair

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {l : ℕ}

def sites (s : Cube (Fin l)) : Finset (Fin l) := univ.filter fun i => s i = true

def sitesEquiv (l : ℕ) : Cube (Fin l) ≃ Finset (Fin l) where
  toFun := sites
  invFun B i := decide (i ∈ B)
  left_inv s := by funext i; simp [sites]
  right_inv B := by ext i; simp [sites]

def onLayer (n : ℕ) (x : Finset (Fin l) → ℝ) (s : Cube (Fin l)) : ℝ :=
  if (sites s).card = n then x (sites s) else 0

private theorem onLayer_symm (n : ℕ) (x : Finset (Fin l) → ℝ) (B : Finset (Fin l)) :
    onLayer n x ((sitesEquiv l).symm B) = if B.card = n then x B else 0 := by
  have h : sites ((sitesEquiv l).symm B) = B := (sitesEquiv l).apply_symm_apply B
  rw [onLayer, h]

private theorem sum_onLayer (n : ℕ) (x : Finset (Fin l) → ℝ) (f : Cube (Fin l) → ℝ) :
    ∑ s, f s * onLayer n x s = ∑ B ∈ univ.powersetCard n, f ((sitesEquiv l).symm B) * x B := by
  rw [← (sitesEquiv l).symm.sum_comp (fun s => f s * onLayer n x s)]
  simp only [onLayer_symm, mul_ite, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext B
  simp [mem_powersetCard]

theorem sum_sq_onLayer (n : ℕ) (x : Finset (Fin l) → ℝ) :
    ∑ s, (onLayer n x s) ^ 2 = layerMass n x := by
  simp only [layerMass, sq]
  rw [sum_onLayer]
  refine sum_congr rfl fun B hB => ?_
  rw [onLayer_symm, ite_eq_left (mem_powersetCard.mp hB).2]

/-- Agreement away from one bit forces deletion of that bit on adjacent layers. -/
private theorem direction_iff {A B : Finset (Fin l)} (h : A.card + 1 = B.card) (i : Fin l) :
    (∀ j, j ≠ i → (sitesEquiv l).symm A j = (sitesEquiv l).symm B j) ↔
      i ∈ B ∧ A = B.erase i := by
  change (∀ j, j ≠ i → decide (j ∈ A) = decide (j ∈ B)) ↔ _
  constructor
  · intro he
    have e : A.erase i = B.erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simpa [mem_erase, hj] using (Bool.eq_iff_iff.mp (he j hj))
    have hi : i ∈ B := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at e
      have le := card_erase_le (s := A) (a := i)
      rw [e] at le
      omega
    refine ⟨hi, ?_⟩
    symm
    exact eq_of_subset_of_card_le (e ▸ erase_subset i A) (by rw [card_erase_of_mem hi]; omega)
  · rintro ⟨_, rfl⟩ j hj
    simp [mem_erase, hj]

/-- Summing into a fixed upper vertex gives exactly the weighted incidence column. -/
private theorem layer_column (w : Fin l → ℝ) {p : ℕ} (hp : 0 < p)
    (x : Finset (Fin l) → ℝ) (B : Finset (Fin l)) (hB : B.card = p) :
    ∑ s, onLayer (p-1) x s * Spectral.adjacency w s ((sitesEquiv l).symm B) =
      upIncidence w x B := by
  simp_rw [mul_comm (onLayer (p-1) x _)]
  rw [sum_onLayer]
  simp only [Spectral.adjacency, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, upIncidence]
  trans ∑ i, if i ∈ B then w i * x (B.erase i) else 0
  · refine sum_congr rfl fun i _ => ?_
    trans ∑ A ∈ univ.powersetCard (p-1), if i ∈ B ∧ A = B.erase i then w i * x A else 0
    · refine sum_congr rfl fun A hA => ?_
      have ha := (mem_powersetCard.mp hA).2
      simp only [direction_iff (A := A) (B := B) (by omega) i]
    by_cases hi : i ∈ B
    · have hm : B.erase i ∈ univ.powersetCard (p-1) :=
        mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hi, hB]⟩
      simp only [hi, true_and, sum_ite_eq', hm, ite_true]
    · simp [hi]
  · rw [← sum_filter]
    simp

theorem edgeSum_onLayer (w : Fin l → ℝ) {p : ℕ} (hp : 0 < p)
    (x y : Finset (Fin l) → ℝ) :
    Spectral.edgeSum w (onLayer (p-1) x) (onLayer p y) =
      ∑ B ∈ univ.powersetCard p, upIncidence w x B * y B := by
  -- `edgeSum` enumerates the cube using classical equality on its abstract index type.
  have dec : (fun a b : Fin l => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin l)) := Subsingleton.elim _ _
  rw [Spectral.edgeSum, dec, sum_comm]
  simp_rw [mul_right_comm (onLayer (p-1) x _) (onLayer p y _) _, ← sum_mul]
  rw [sum_onLayer p y (fun t => ∑ s, onLayer (p-1) x s * Spectral.adjacency w s t)]
  refine sum_congr rfl fun B hB => ?_
  rw [layer_column w hp x B (mem_powersetCard.mp hB).2]

#check sum_sq_onLayer
#print axioms sum_sq_onLayer
#check edgeSum_onLayer
#print axioms edgeSum_onLayer
end PartialComposition.Weighted
