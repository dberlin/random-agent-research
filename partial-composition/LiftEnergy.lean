module

public import LiftMargin

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset ProductLaw
open scoped Classical
variable {I B D : Type} [Fintype I] [Fintype B] [Fintype D]

def energy (U : D → Cube I → ℝ) := unifAvg fun x => ∑ t, (U t x)^2

def density (U : D → Cube I → ℝ) (s : Finset I) := ∑ t, (walshCoeff (U t) s)^2

lemma parseval (U : D → Cube I → ℝ) : ∑ s, density U s = energy U := by
  unfold density energy
  rw [sum_comm,unifAvg_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [sq,walsh_parseval]

lemma energy_le {U : D → Cube I → ℝ} {L : ℝ} (u : ∀ x, ∑ t, (U t x)^2 ≤ L) :
    energy U ≤ L := (unifAvg_mono u).trans_eq (unifAvg_const _)

lemma schwarz (U : D → Alice I B → ℝ) (W : D → Bob I B → ℝ) (a : I → B) (r : ℕ) :
    (∑ s ∈ high I r, |coeff U W a s|)^2 ≤
    (∑ s ∈ high I r, density U (select a s)) * energy (restrict W a) := by
  let u := fun p : Finset I × D => |walshCoeff (U p.2) (select a p.1)|
  let w := fun p : Finset I × D => |walshCoeff (restrict W a p.2) p.1|
  have h := sum_mul_sq_le_sq_mul_sq (high I r ×ˢ univ) u w
  simp only [sum_product,u,w,sq_abs] at h
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ?_ 2).trans (h.trans ?_)
  · refine sum_le_sum fun s _ => (abs_sum_le_sum_abs ..).trans ?_
    exact sum_le_sum fun t _ => by rw [abs_mul,mul_comm]
  · apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    rw [← parseval]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- A mean-square bound suffices for Alice's factors; Bob's factors need
    only a mean-square bound on each fiber. This permits the ordinary
    column-space factorization without an entrywise bound on its basis. -/
theorem lifting_energy {f : Promise (Cube I)} {α η : ℝ} (hη : 0 < η) (ha : η < α)
    (hf : ∃ z b, f z = some b) (k : 0 < Fintype.card B)
    {R : Matrix (Alice I B) (Bob I B) ℝ} {U : D → Alice I B → ℝ} {W : D → Bob I B → ℝ}
    (v : Valid f α R) (h : Factors R U W) {L : ℝ} (l : 0 ≤ L)
    (hw : ∀ a, energy (restrict W a) ≤ L) :
    (loss α η)^2 * (Fintype.card B:ℝ)^degreeAt f η ≤ energy U * L := by
  let r := degreeAt f η
  let H := fun a => ∑ s ∈ high I r, density U (select a s)
  have nn (t) : 0 ≤ density U t := sum_nonneg fun _ _ => sq_nonneg _
  have low (a) : (loss α η)^2 ≤ H a * L := by
    have pos : 0 < loss α η := div_pos (sub_pos.mpr ha) (by linarith)
    exact (pow_le_pow_left₀ pos.le (address_lower hη hf v h a) 2).trans
      ((schwarz U W a r).trans (mul_le_mul_of_nonneg_left (hw a) (sum_nonneg fun _ _ => nn _)))
  have s := sum_le_sum (s:=univ) fun a _ => low a
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul] at s
  have q := packing k r _ nn
  rw [parseval] at q
  have nk : 0 < (Fintype.card B:ℝ) := by exact_mod_cast k
  have pos : 0 < (Fintype.card (I → B):ℝ) := by rw [Fintype.card_fun]; positivity
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ((Fintype.card (I → B):ℝ)*(loss α η)^2) * (Fintype.card B:ℝ)^r := by unfold r; ring
    _ ≤ ((∑ a, H a)*L) * (Fintype.card B:ℝ)^r := mul_le_mul_of_nonneg_right s (by positivity)
    _ = ((Fintype.card B:ℝ)^r * ∑ a, H a) * L := by ring
    _ ≤ ((Fintype.card (I → B):ℝ) * energy U)*L := mul_le_mul_of_nonneg_right q l
    _ = _ := mul_assoc ..

end PartialComposition.Pattern
