module

public import QuerySyndrome
public import QueryRows

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open ProductLaw Finset
open scoped Classical
variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

/-- Density of a point mass with respect to fair input bits. -/
lemma delta (a b : Cube R) : (if a = b then (Fintype.card (Cube R):ℝ) else 0) =
    ∑ v, walsh v a * walsh v b := by
  let f (y : Cube R) := if a = y then (Fintype.card (Cube R):ℝ) else 0
  have coeff (v : Finset R) : walshCoeff f v = walsh v a := by
    rw [walshCoeff,unifAvg,smul_eq_mul]
    simp only [f,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,← mul_assoc,
      inv_mul_cancel₀ (card_cube_pos R).ne',one_mul]
  simpa only [coeff] using walsh_expansion f b

def fiber (H : K → R → Bool) (e : K ↪ I) (a : Cube R) (x : Cube I) :=
  fair x * (if a = syndrome H (x ∘ e) then (Fintype.card (Cube R):ℝ) else 0)

lemma fiber_nn (H : K → R → Bool) (e : K ↪ I) (a : Cube R) (x : Cube I) :
    0 ≤ fiber H e a x := by
  unfold fiber fair
  split <;> positivity

lemma fiber_mean (H : K → R → Bool) (e : K ↪ I) (a : Cube R) (s : Finset I) :
    (∑ x, fiber H e a x * walsh s x) =
      ∑ v, walsh v a * (if (combination H v).map e = s then 1 else 0) := by
  simp only [fiber,delta,pull,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← walsh_orthog,← fair_avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {H : K → R → Bool}

lemma fiber_mass (dist : Distance H) (pos : 0 < Fintype.card K / 4) (e : K ↪ I) (a : Cube R) :
    ∑ x, fiber H e a x = 1 := by
  have h := fiber_mean H e a ∅
  have emp (x : Cube I) : walsh ∅ x = 1 := by simp [walsh]
  simp only [emp,mul_one] at h
  rw [h,sum_eq_single ∅]
  · simp [combination,walsh,show (1:ℝ) ≠ -1 by norm_num]
  · intro v _ ne
    have big := dist v (nonempty_iff_ne_empty.mpr ne)
    have p : (combination H v).map e ≠ ∅ := nonempty_iff_ne_empty.mp
      (card_pos.mp (by rw [card_map]; exact pos.trans_le big))
    simp [p]
  · simp

lemma fiber_orthogonal (dist : Distance H) (e : K ↪ I) (a : Cube R) {d : ℕ}
    (wide : 2*d < Fintype.card K / 4) :
    Orthogonal (fiber H e a) (fun s => (s ∩ univ.map e).card ≤ d) := by
  intro s t hs ht ne
  simp only [walsh_mul]
  rw [fiber_mean]
  refine sum_eq_zero fun v _ => ?_
  have diff : (combination H v).map e ≠ symmDiff s t := by
    intro eq
    by_cases h : v = ∅
    · apply ne
      apply symmDiff_eq_bot.mp
      rw [← eq,h]
      simp [combination,show (1:ℝ) ≠ -1 by norm_num]
    have big := dist v (nonempty_iff_ne_empty.mpr h)
    have sub : (combination H v).map e ⊆ (s ∩ univ.map e) ∪ (t ∩ univ.map e) := by
      intro i hi
      have u : i ∈ univ.map e := by
        obtain ⟨w,_,hw⟩ := mem_map.mp hi
        exact mem_map.mpr ⟨w,mem_univ _,hw⟩
      rw [eq] at hi
      rcases mem_symmDiff.mp hi with q|q
      · exact mem_union_left _ (mem_inter.mpr ⟨q.1,u⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨q.1,u⟩)
    have size := (card_le_card sub).trans (card_union_le _ _)
    rw [card_map] at size
    omega
  rw [ite_eq_right diff,mul_zero]

end PartialComposition.Quantum.Comparison
