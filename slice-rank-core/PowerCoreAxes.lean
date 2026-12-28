module

public import PowerCoreWeighted

/-! Theorem 32: all outer members stay fixed, so the reciprocal budget
has exactly k terms. In particular there is no singleton-list surcharge. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I F R : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  [∀ i, Fintype (X i)] {s ε a χ : ℝ} {ρ : I → ℝ} {b : ℕ}

theorem AxesAt.finsets {T : R → (∀ i, X i) → F} (box : AxesAt s ρ T ε b)
    (hs : 1 < s) (hr : ∀ i, 0 < ρ i) :
    ∃ C : ∀ i, Finset (X i), (∀ i, (C i).card = min b (Fintype.card (X i))) ∧
      (1-ε)*energy s ρ T ≤ energy s ρ (fun r (y : ∀ i, C i) => T r (fun i => (y i).val)) := by
  obtain ⟨f,h⟩ := box
  let C := fun i => univ.map (f i)
  let g := fun i y => (⟨f i y,mem_map.mpr ⟨y,mem_univ _,rfl⟩⟩ : C i)
  exact ⟨C,fun i => by simp [C],h.trans (energy_restrict_le hs hr g id
    (fun r (y : ∀ i, C i) => T r (fun i => (y i).val)))⟩

theorem axes_floor (hs : 1 < s) (hs' : s ≤ 2) (T : R → (∀ i, X i) → F)
    (he : 0 < ε) (he' : ε < 1) :
    let ρ := fun _ : I => (1 : ℝ)
    AxesAt s ρ T ε ⌊lossScale s ρ*Fintype.card I*energy s ρ T/ε⌋₊ := by
  dsimp only
  apply axes_at hs hs' (fun _ => le_rfl) T he he' (fun z => by simp [z])
  intro hp
  let H := lossScale s (fun _ : I => 1)*Fintype.card I*energy s (fun _ => 1) T
  have low : 1 ≤ H := by
    unfold H
    rw [mul_right_comm]
    exact one_le_mul_of_one_le_of_one_le (scale_floor hs hs' T hp)
      (by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos))
  have lower : 1 ≤ H/ε := (one_le_div he).mpr (he'.le.trans low)
  have bound := Nat.lt_floor_add_one (H/ε)
  refine ⟨Nat.floor_pos.mpr lower,?_⟩
  change H*(1-ε)/ε ≤ (⌊H/ε⌋₊ : ℝ)
  rw [mul_sub,mul_one,sub_div,mul_div_cancel_right₀ _ he.ne']
  linarith only [bound,low]

def colourTolerance (s χ : ℝ) := s*(s-1)/(16*2^s*χ)

theorem colour_range (hs : 1 < s) (hs' : s ≤ 2) (hc : 1 ≤ χ) :
    0 < colourTolerance s χ ∧ colourTolerance s χ < 1 := by
  have sp : 0 < s-1 := by linarith
  have p := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 0 ≤ s)
  unfold colourTolerance
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  have h := mul_le_mul hs' (show s-1 ≤ 1 by linarith) sp.le (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [h,one_le_mul_of_one_le_of_one_le p hc]

theorem axes_cap_identity (ha : 1 ≤ a) (hc : 1 ≤ χ) (A : ℝ) :
    let s := 1+1/a
    let k := (Fintype.card I : ℝ)
    lossScale s (fun _ : I => 1)*k*A/colourTolerance s χ = 8*a^2*(2*k)^s*χ*A := by
  have ap : 0 < a := by linarith
  have kp : 0 < (Fintype.card I : ℝ) := by positivity
  have cp : 0 < χ := by linarith
  dsimp only
  rw [manuscript_scale ha,colourTolerance,add_sub_cancel_left,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) kp.le,Real.rpow_add kp,Real.rpow_one]
  field_simp; ring

theorem colour_core (ha : 1 ≤ a) (hc : 1 ≤ χ) (T : R → (∀ i, X i) → F) :
    let s := 1+1/a
    let k := (Fintype.card I : ℝ)
    let A := energy s (fun _ => 1) T
    AxesAt s (fun _ => 1) T (colourTolerance s χ) ⌊8*a^2*(2*k)^s*χ*A⌋₊ := by
  have ap : 0 < a := by linarith
  have sp : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr ap)
  have le : 1+1/a ≤ 2 := by linarith only [(div_le_one ap).mpr ha]
  obtain ⟨he,he'⟩ := colour_range sp le hc
  have h := axes_floor sp le T he he'
  dsimp only at h
  rw [axes_cap_identity ha hc] at h
  exact h

theorem quadratic_colour_core (hc : 1 ≤ χ) (T : R → (∀ i, X i) → F) :
    let A := energy 2 (fun _ => 1) T
    AxesAt 2 (fun _ => 1) T (1/(32*χ)) ⌊32*(Fintype.card I : ℝ)^2*χ*A⌋₊ := by
  have h := colour_core (a:=1) le_rfl hc T
  have eq : colourTolerance 2 χ = 1/(32*χ) := by
    unfold colourTolerance
    rw [Real.rpow_two]; ring
  have cap (k : ℝ) : 8*(2*k)^2 = 32*k^2 := by ring
  simpa only [div_one,show (1 : ℝ)+1 = 2 by norm_num,one_pow,mul_one,eq,Real.rpow_two,cap] using h

#check AxesAt.finsets
#print axioms AxesAt.finsets
#check axes_floor
#print axioms axes_floor
#check colour_range
#print axioms colour_range
#check axes_cap_identity
#print axioms axes_cap_identity
#check colour_core
#print axioms colour_core
#check quadratic_colour_core
#print axioms quadratic_colour_core
end SliceCore.TensorTransport.Power
