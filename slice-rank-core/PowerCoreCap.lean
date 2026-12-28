module

public import PowerCoreBox
public import PowerCoreFloor

/-! Fractional retention. A zero-cost input has cap zero. Rounding down
is available for unit weights; arbitrary multipliers allow a ceiling. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I F R : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  [∀ i, Fintype (X i)] {s ε : ℝ} {ρ : I → ℝ}

theorem retain_of_budget {M N H : ℝ} {b : ℕ} (hm : 0 < M) (hn : 0 < N) (hb : 0 < b)
    (he : 0 < ε) (he' : ε < 1) (enough : H*M*(1-ε)/ε ≤ b)
    (recip : 1/N ≤ 1/M+H/b) : (1-ε)*M ≤ N := by
  have hp : 0 < 1-ε := by linarith
  have bp : 0 < (b : ℝ) := by positivity
  have bound : 1/M+H/b ≤ 1/((1-ε)*M) := by
    rw [div_le_iff₀ he] at enough
    field_simp
    linarith only [enough]
  exact (one_div_le_one_div hn (mul_pos hp hm)).mp (recip.trans bound)

variable [Fintype R]

def CoreAt (s : ℝ) (ρ : I → ℝ) (T : R → (∀ i, X i) → F) (ε : ℝ) (b : ℕ) : Prop :=
  ∃ (C : ∀ i, Finset (X i)) (Q : Finset R),
    (∀ i, (C i).card = min b (Fintype.card (X i))) ∧ Q.card = min b (Fintype.card R) ∧
    (1-ε)*energy s ρ T ≤ energy s ρ (subfamily T C Q)

theorem core_at (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (T : R → (∀ i, X i) → F) (he : 0 < ε) (he' : ε < 1) {b : ℕ}
    (zero : energy s ρ T = 0 → b = 0)
    (enough : 0 < energy s ρ T → 0 < b ∧
      lossScale s ρ*((Fintype.card I : ℝ)+1)*energy s ρ T*(1-ε)/ε ≤ b) : CoreAt s ρ T ε b := by
  rcases (energy_nonneg hs hr T).eq_or_lt with eq | hp
  · rw [zero eq.symm]
    refine ⟨fun _ => ∅,∅,by simp,by simp,?_⟩
    rw [← eq,mul_zero]
    exact energy_nonneg hs hr _
  obtain ⟨hb,cap⟩ := enough hp
  obtain ⟨C,Q,sides,count,pos,recip⟩ := retained_core hs hs' hr T hb hp
  exact ⟨C,Q,sides,count,retain_of_budget hp pos hb he he' cap recip⟩

theorem ceiling_core (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (T : R → (∀ i, X i) → F) (he : 0 < ε) (he' : ε < 1) :
    CoreAt s ρ T ε ⌈lossScale s ρ*((Fintype.card I : ℝ)+1)*energy s ρ T/ε⌉₊ := by
  apply core_at hs hs' hr T he he' (fun z => by simp [z])
  intro hp
  have sp : 0 < s-1 := by linarith
  have sum := sum_pos (s:=univ) (fun i _ => Real.rpow_pos_of_pos (hr i) (-1/(s-1))) univ_nonempty
  have lp : 0 < lossScale s ρ := by unfold lossScale; positivity
  refine ⟨Nat.ceil_pos.mpr (by positivity),le_trans ?_ (Nat.le_ceil _)⟩
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith)) he.le

theorem floor_core (hs : 1 < s) (hs' : s ≤ 2) (T : R → (∀ i, X i) → F)
    (he : 0 < ε) (he' : ε < 1) :
    let ρ := fun _ : I => (1 : ℝ)
    CoreAt s ρ T ε ⌊lossScale s ρ*((Fintype.card I : ℝ)+1)*energy s ρ T/ε⌋₊ := by
  dsimp only
  apply core_at hs hs' (fun _ => zero_lt_one) T he he' (fun z => by simp [z])
  intro hp
  let H := lossScale s (fun _ : I => 1)*((Fintype.card I : ℝ)+1)*energy s (fun _ => 1) T
  have low : 1 ≤ H := by
    unfold H
    rw [mul_right_comm]
    exact one_le_mul_of_one_le_of_one_le (scale_floor hs hs' T hp) (by simp)
  have lower : 1 ≤ H/ε := (one_le_div he).mpr (he'.le.trans low)
  have bound := Nat.lt_floor_add_one (H/ε)
  refine ⟨Nat.floor_pos.mpr lower,?_⟩
  change H*(1-ε)/ε ≤ (⌊H/ε⌋₊ : ℝ)
  rw [mul_sub,mul_one,sub_div,mul_div_cancel_right₀ _ he.ne']
  linarith only [bound,low]

/-- Active-only simultaneous covers use the list as one shortened object
but not as an extra weighted direction. The constant uses the true k. -/
theorem manuscript_core {a : ℝ} (ha : 1 ≤ a) (T : R → (∀ i, X i) → F)
    (he : 0 < ε) (he' : ε < 1) :
    let s := 1+1/a
    let k := (Fintype.card I : ℝ)
    let L := (a+1)*k^(1/a)/2
    let A := energy s (fun _ => 1) T
    CoreAt s (fun _ => 1) T ε ⌊L*(k+1)*A/ε⌋₊ := by
  have ap : 0 < a := by linarith
  have sp : 1 < 1+1/a := by simp [ap]
  have le : 1+1/a ≤ 2 := by linarith only [(div_le_one ap).mpr ha]
  simpa only [manuscript_scale ha] using floor_core sp le T he he'

#check retain_of_budget
#print axioms retain_of_budget
#check core_at
#print axioms core_at
#check ceiling_core
#print axioms ceiling_core
#check floor_core
#print axioms floor_core
#check manuscript_core
#print axioms manuscript_core
end SliceCore.TensorTransport.Power
