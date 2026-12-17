module
public import QBatch
@[expose] public section
namespace MissingWord.Quantum.Block
open MissingWord.Xor Finset Function
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {n a j K L R : ℕ}

namespace mass

theorem nonneg (v : I → ℝ) (p : I → Prop) : 0≤mass v p := by
  apply sum_nonneg; intro i _; split; exact sq_nonneg _; exact le_rfl

theorem neg (v : I → ℝ) (p : I → Prop) :
    mass v (fun i => ¬p i) = mass v (fun _ => True)-mass v p := by
  unfold mass; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
  by_cases e : p i <;> simp [e]

theorem power (v : I → ℝ) (p : I → Prop) (L : ℕ) :
    mass (fun f : Fin L → I => ∏ l,v (f l)) (fun f => ∀ l,p (f l)) = (mass v p)^L := by
  have q := Fintype.prod_sum (κ:=fun _ : Fin L => I) (fun _ i => if p i then (v i)^2 else 0)
  simpa only [mass,Fintype.prod_ite_zero,prod_pow,prod_const,card_univ,Fintype.card_fin] using q.symm

theorem everything (v : I → ℝ) (e : mass v (fun _ => True)=1) (L : ℕ) :
    mass (fun f : Fin L → I => ∏ l,v (f l)) (fun _ => True) = 1 := by
  simpa [e] using power v (fun _ => True) L
end mass

theorem trial_mass (a j : ℕ) (z : Label n) (x y : Instance n) (p : Trial n j → Prop) :
    mass (amplitude a j z x y) p = avg fun s : Seed n j => avg fun i : Wire n =>
      if p (s,i) then (state a (marks (leftInput x) (rightInput y z) s) j i)^2 else 0 := by
  unfold mass avg; rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl; intro s _; rw [← mul_assoc,Finset.mul_sum]; apply sum_congr rfl
  intro i _; rw [amplitude,mul_pow,mul_pow,scale_sq,scale_sq]; split <;> simp

theorem trial_total (a j : ℕ) (z : Label n) (x y : Instance n) :
    mass (amplitude a j z x y) (fun _ => True)=1 := by
  rw [trial_mass]; simp only [ite_true,normalized,avg.const]

theorem trial_error (x y : Instance n) (z : Label n) (p : 0<K) (l : 4*K≤2^n)
    (e : z ∉ valid x y) (b : (rows x y z).card≤K) :
    mass (amplitude (stride K) (depth n K) z x y)
      (fun i => leftInput x i.2 ≠ rightInput y z i.2) ≤ 1-1/(72*(K:ℝ)) := by
  rw [show (fun i : Trial n (depth n K) => leftInput x i.2 ≠ rightInput y z i.2) =
      (fun i => ¬leftInput x i.2 = rightInput y z i.2) from rfl,mass.neg,trial_total,trial_mass]
  apply sub_le_sub_left
  apply le_trans (bounded_hits _ _ p l (nonempty_iff_ne_empty.mpr (mt (correct_iff ..).mpr e)) b)
  apply avg.mono; intro s; apply avg.mono; intro i; split <;> simp_all

theorem candidate_mass (a j R : ℕ) (x y : Instance n) (p : Attempt n j R → Prop) :
    mass (weight n a j R () x y) p = avg fun z : Label n =>
      mass (parallel (amplitude a j) R z x y) (fun t => p (z,t)) := by
  unfold mass avg; rw [Fintype.sum_prod_type,Finset.mul_sum]; apply sum_congr rfl
  intro z _; rw [Finset.mul_sum]; apply sum_congr rfl; intro t _
  rw [weight,mul_pow,scale_sq]; split <;> simp

theorem repeated_total (a j R : ℕ) (z : Label n) (x y : Instance n) :
    mass (parallel (amplitude a j) R z x y) (fun _ => True) = 1 :=
  mass.everything _ (trial_total ..) _

theorem candidate_total (a j R : ℕ) (x y : Instance n) :
    mass (weight n a j R () x y) (fun _ => True) = 1 := by
  rw [candidate_mass]; simp only [repeated_total,avg.const]

theorem counting (x y : Instance n) : avg (fun z => ((rows x y z).card:ℝ)) = 1/2 := by
  have h (z : Label n) : ((rows x y z).card:ℝ) =
      ∑ i : Wire n, if z=plus x y (index n i) then (1:ℝ) else 0 := by
    simp [rows,hits,match_iff,sum_boole]
  simp only [avg,h]; rw [sum_comm]
  simp [Label,Wire,pow_succ]

theorem probability_half (x y : Instance n) :
    avg (fun z : Label n => if z ∉ valid x y then (1:ℝ) else 0) ≤ 1/2 := by
  rw [← counting x y]; apply avg.mono; intro z; split
  · rename_i h
    have t : 1≤(rows x y z).card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt (correct_iff ..).mpr h))
    exact_mod_cast t
  · positivity

theorem invalid (a j R : ℕ) (x y : Instance n) :
    mass (weight n a j R () x y) (fun i => i.1 ∉ valid x y) ≤ 1/2 := by
  rw [candidate_mass]; apply le_trans _ (probability_half x y); apply avg.mono; intro z
  by_cases t : z ∉ valid x y
  · simp [t,repeated_total]
  · simp [t,mass]

def epsilon (K R : ℕ) : ℝ := 1/(2*(K:ℝ))+(1-1/(72*(K:ℝ)))^R

theorem wrong_bound (x y : Instance n) (p : 0<K) (l : 4*K≤2^n) (R : ℕ) :
    mass (weight n (stride K) (depth n K) R () x y) (wrong x y) ≤ epsilon K R := by
  let j := depth n K
  let v := amplitude (n:=n) (stride K) j
  let b := 1-1/(72*(K:ℝ))
  have k : (1:ℝ)≤K := by exact_mod_cast p
  have b0 : 0≤b := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [candidate_mass]
  suffices h : avg (fun z => (K:ℝ)⁻¹ * ((rows x y z).card:ℝ)+b^R) = epsilon K R by
    rw [← h]; apply avg.mono; intro z
    by_cases e : z ∉ valid x y
    · have eq : mass (parallel v R z x y) (fun t => wrong x y (z,t)) =
          (mass (v z x y) (fun i => leftInput x i.2 ≠ rightInput y z i.2))^R := by
        unfold parallel
        simpa [wrong,e,missed] using mass.power (v z x y)
          (fun i => leftInput x i.2 ≠ rightInput y z i.2) R
      rw [eq]
      by_cases q : (rows x y z).card ≤ K
      · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (mass.nonneg ..) (trial_error x y z p l e q) _)
      · have t : mass (v z x y) (fun i => leftInput x i.2 ≠ rightInput y z i.2) ≤ 1 := by
          apply le_trans _ (trial_total (stride K) j z x y).le
          apply sum_le_sum; intro i _; simp only [ite_true]; split; exact le_rfl; exact sq_nonneg _
        have u : (1:ℝ) ≤ (K:ℝ)⁻¹*((rows x y z).card:ℝ) := by
          rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),one_mul]; exact_mod_cast (Nat.le_of_not_ge q)
        apply le_trans _ (le_add_of_le_of_nonneg u (pow_nonneg b0 _))
        simpa only [one_pow] using pow_le_pow_left₀ (mass.nonneg ..) t R
    · simp only [wrong,e,false_and,mass,ite_false,sum_const_zero]; positivity
  rw [avg.add,avg.mul,counting,avg.const,epsilon]; unfold b; ring

theorem success (x y : Instance n) (p : 0<K) (l : 4*K≤2^n) (R L : ℕ) :
    1-L*epsilon K R-(1/2:ℝ)^L ≤ mass (parallel (weight n (stride K) (depth n K) R) L () x y)
      (fun t => ∃ z ∈ valid x y,pick x t (transmit y t)=some z) := by
  let v := weight n (stride K) (depth n K) R () x y
  let w := fun t : Transcript n (depth n K) R L => ∏ i,v (t i)
  have good : 1-L*epsilon K R ≤ mass w (fun t => ∀ i,¬wrong x y (t i)) := by
    rw [show mass w (fun t => ∀ i,¬wrong x y (t i)) = _ from mass.power v (fun i => ¬wrong x y i) L,
      mass.neg,show mass v (fun _ => True)=1 from candidate_total ..]
    have h : mass v (wrong x y) ≤ 1 := by
      have z := mass.nonneg v (fun i => ¬wrong x y i); rw [mass.neg] at z
      exact (sub_nonneg.mp z).trans_eq (candidate_total ..)
    have g := one_add_mul_le_pow (by linarith : -2 ≤ -mass v (wrong x y)) L
    rw [sub_eq_add_neg 1 (mass ..)]
    apply le_trans _ g
    have e : mass v (wrong x y) ≤ epsilon K R := wrong_bound x y p l R
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) L)]
  have bad : mass w (fun t => ∀ i,(t i).1 ∉ valid x y) ≤ (1/2:ℝ)^L := by
    unfold w; rw [mass.power v (fun i => i.1 ∉ valid x y)]
    exact pow_le_pow_left₀ (mass.nonneg ..) (invalid ..) _
  apply le_trans (sub_le_sub good bad)
  change _ ≤ mass w _
  unfold mass; rw [← sum_sub_distrib]; apply sum_le_sum; intro t _
  by_cases h : ∀ i,¬wrong x y (t i)
  · rw [ite_eq_left h]; split
    · rw [sub_self]; split; exact sq_nonneg _; exact le_rfl
    · rename_i q; rw [ite_eq_left (accepted x y t h q),sub_zero]
  · rw [ite_eq_right h]; split_ifs <;> nlinarith [sq_nonneg (w t)]

#print axioms counting
#print axioms wrong_bound
#print axioms success
end
end MissingWord.Quantum.Block
