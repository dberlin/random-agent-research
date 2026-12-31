module
public import MixedCertifiedSlice

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedDouble
open Finset Sketch MixedInput ProductPanel Counted
variable {n d : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ) (q : ℕ) {τ : ℚ}

def base (τ : ℚ) := msize P q τ + Certified.certificateSize D U

theorem base_le (τ : ℚ) :
    2 ≤ base P D U q τ ∧ n ≤ base P D U q τ ∧ P.sourceSize D U q ≤ base P D U q τ ∧
    scalarBits τ ≤ base P D U q τ ∧ ⌈1/τ⌉₊ ≤ base P D U q τ := by
  have hn := P.nL_card_I (q:=q) (L:=P.normSize q) le_rfl
  rw [Fintype.card_fin] at hn
  have := msize_two P q τ
  unfold base sourceSize msize at *
  omega

private lemma bundle {H w : ℕ} (h : 2 ≤ H) (size : Certified.certificateSize D U ≤ H)
    (hw : w ≤ 4*H+1) :
    Certified.certificateSize (lift D 1) (lift U w) ≤ H^6 ∧ PanelCost.size (bitsAt (lift U w)) ≤ H^16 := by
  have orig := (Certified.certificate_le D U ()).trans size
  have one : scalarBits ((1:ℕ):ℚ) = 2 := by norm_num [scalarBits]
  have log : extraBits w ≤ 4*H+1 := (Nat.log_le_self _ _).trans hw
  have a (i) : scalarBits (lift D 1 i : ℚ) + (extraBits (lift U w i)+1) ≤ 4*H+4 := by
    cases i <;> simp only [lift] <;> omega
  have k : Fintype.card Slot = 4 := rfl
  have scale : 4*H+4 ≤ H^4 := by
    have := Nat.pow_le_pow_left h 3
    rw [pow_succ H 3]; nlinarith
  constructor
  · refine (sum_le_sum (s:=univ) fun i _ => a i).trans ?_
    rw [sum_const,card_univ,k,smul_eq_mul]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) scale).trans_eq (pow_add H 2 4).symm
  · unfold PanelCost.size
    refine le_trans (b:=∏ _ : Slot, H^4) (Finset.prod_le_prod fun i _ => ?_) ?_
    · have := a i
      have two := two_le_scalarBits (lift D 1 i)
      unfold bitsAt
      omega
    · rw [prod_const,card_univ,k,← pow_mul]

/-- The original size and tolerance bounds apply to the raw rows of
    the doubled instance. The alternative multiplier and new panel cost
    are bounded independently, never by a default-width read promise. -/
theorem size_bound (ht : 0 < τ) (j : ℕ) (u : Fin n → Bool) (l : ℕ) (hj : j ≤ n) (hl : l ≤ 2*n) :
    (double P j u l).baseAt (lift D 1) (lift U (2*j+l+1)) (fun _ => 1/2) (tol τ j) q ≤
      (base P D U q τ ^ 2)^50 := by
  let H := base P D U q τ
  obtain ⟨two,hn,_,_,_⟩ := base_le P D U q τ
  have cert : Certified.certificateSize D U ≤ H := Nat.le_add_left _ _
  have raw := dSz_le P q ht j u l hl hj
  have old : msize P q τ ≤ H := Nat.le_add_right _ _
  obtain ⟨a,b⟩ := bundle D U two cert (w:=2*j+l+1) (by omega)
  have c := raw.trans (Nat.pow_le_pow_left old 50)
  have a' := pw_mono two a (by decide : 6 ≤ 50)
  have b' := pw_mono two b (by decide : 16 ≤ 50)
  have goal : 4*H^50 ≤ (H^2)^50 := by
    rw [← pow_mul]
    exact pw_mono two (pw_mul (Nat.pow_le_pow_left two 2) (le_refl (H^50))) (by decide : 2+50 ≤ 2*50)
  change _ ≤ (H^2)^50
  unfold baseAt sizeAt
  unfold H at *
  omega

private lemma weight_price {H j l : ℕ} (two : 2 ≤ H) (hj : j ≤ H) (hl : l ≤ 2*H) :
    (weightBound j l).cost ≤ H^64 := by
  have b : 4*H ≤ H^3 := by rw [pow_succ H 2]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two 2)
  have c₁ : opCost ((2:ℕ):ℚ) (j:ℚ) ≤ opB (H^3) :=
    opCost_fits (Fits.natLe (by omega)) (Fits.natLe (by omega))
  have c₂ : opCost ((2*j:ℕ):ℚ) (l:ℚ) ≤ opB (H^3) :=
    opCost_fits (Fits.natLe (by omega)) (Fits.natLe (by omega))
  have c₃ : opCost ((2*j+l:ℕ):ℚ) ((1:ℕ):ℚ) ≤ opB (H^3) :=
    opCost_fits (Fits.natLe (by omega)) (Fits.natLe (by omega))
  simp only [weightBound,bind_cost,nmulc_cost,naddc_cost,nmulc_val,naddc_val]
  have fee := opB_le_pow two (le_refl (H^3))
  exact pw_mono two (pw_add two (c₁.trans fee) (pw_add two (c₂.trans fee) (c₃.trans fee))) (by decide)

theorem setup_bound (τ : ℚ) (j l : ℕ) (hj : j ≤ n) (hl : l ≤ 2*n) :
    doubleReads (P.sourceSize D U q) n + (sliceNumbers τ j l).cost + (weightBound j l).cost ≤
      (base P D U q τ ^ 2)^64 := by
  obtain ⟨two,hn,src,s,_⟩ := base_le P D U q τ
  rw [← pow_mul]
  exact pw_mono two (pw_add two (slice_setup_le two src hn hj hl s)
    (weight_price two (hj.trans hn) (by omega))) (by decide)

end ThresholdCounting.Mixed.CertifiedDouble
