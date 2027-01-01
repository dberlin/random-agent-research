module

public import FaceRoundDelete
public import FaceRoundLoss

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] {p z t : ι → ℝ} {m q : ℕ} {E : Expect ι}
variable {X : ι → ι → ℝ} {b : ℝ}

def chosen (z : ι → ℝ) := univ.filter fun i => z i = 1

lemma Outcome.as_bit (hz : Outcome m p z) (i : ι) : z i = if z i = 1 then 1 else 0 := by
  rcases hz.2.1 i with h|h <;> simp [h]

lemma Outcome.card (hz : Outcome m p z) : (chosen z).card = m := by
  have h := hz.1.2
  rw [sum_congr rfl (fun i _ => hz.as_bit i),← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

lemma Outcome.form (hz : Outcome m p z) (ht : Outcome m p t) (X : ι → ι → ℝ) :
    bilinear X z t = ∑ i ∈ chosen z, ∑ j ∈ chosen t, X i j := by
  unfold bilinear chosen
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases hz.2.1 i with h|h
  · simp [h]
  rw [sum_filter,ite_eq_left h]
  exact sum_congr rfl fun j _ => by
    rcases ht.2.1 j with e|e <;> simp [h,e]

lemma Law.bilinear_mean (h : Law m p E) (X : ι → ι → ℝ) (v : ι → ℝ) :
    E (fun z => bilinear X v z) = bilinear X v p := by
  unfold bilinear
  rw [map_total E univ (fun i z => ∑ j, v i*X i j*z j)]
  refine sum_congr rfl fun i _ => ?_
  rw [map_total E univ (fun j z => v i*X i j*z j)]
  exact sum_congr rfl fun j _ => by rw [map_factor,h.mean]

lemma Law.quadratic_mass (h : Law m p E) (hb : 0 ≤ b) (hX : SmallBlocks X q b)
    (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) (hn : ∀ i j, 0 ≤ X i j)
    (hq : 2 ≤ q) (hm : m ≤ q) : bilinear X p p ≤ 6*b*m := by
  classical
  rw [← h.bilinear_mean X p]
  apply h.upper
  intro z hz
  rw [bilinear_symm hs p z,← h.bilinear_mean X z]
  apply h.upper
  intro t ht
  let I := chosen z ∪ chosen t
  have hi : I.card ≤ 2*m := by
    refine (card_union_le _ _).trans ?_
    rw [hz.card,ht.card,two_mul]
  rw [hz.form ht]
  refine le_trans ?_ (hX.twice hs hd hq hb hm I hi)
  have hu : chosen z ⊆ I := subset_union_left
  have hv : chosen t ⊆ I := subset_union_right
  exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (f := X i) hv (fun j _ _ => hn i j)).trans
    (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => sum_nonneg fun j _ => hn i j))

theorem Law.twelve (h : Law m p E) (hp : Feasible m p) (hm : 0 < m) (hmq : m ≤ q)
    (hq : 2 ≤ q) (hb : 0 ≤ b) (hX : SmallBlocks X q b)
    (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) (hn : ∀ i j, 0 ≤ X i j)
    (hc : NegativeOn X univ) : loss X p E ≤ 12*b := by
  classical
  apply (h.loss_le hp hm hc hs hd).trans
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
  linarith only [h.quadratic_mass hb hX hs hd hn hq hmq]

end PachSelection.GramLift.Rounding
