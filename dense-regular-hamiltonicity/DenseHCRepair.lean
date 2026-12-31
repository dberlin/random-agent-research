module

public import DenseHCLevels

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

/-- Scale-specific budget, with the primary grouping threshold factored out. -/
theorem scaled_budget (K ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    budget K (K ^ 2 * ℓ) ≤ budget K (K ^ 2) * ℓ := by
  unfold budget
  have h := Nat.mul_le_mul_left (K ^ 3) hℓ
  rw [Nat.mul_one] at h
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul]
  exact Nat.add_le_add h (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))

/-- The threshold H is independent of the tolerance. The same statement works
at *every smaller* off-label mass, without a new graph hypothesis. -/
def Repair (K H : ℕ) (C κ η σ : ℝ) : Prop :=
  ∀ {V I : Type} [Fintype V] [Nontrivial V] [Fintype I]
    {W : Flow V} {p : Labels V I} {G : DGraph V} {ℓ : ℕ} {g : I → I},
    Fintype.card I ≤ K → Flow.Uniform W C → Flow.Light W p κ →
    Legal false G → (∀ i j, 0 < W i j → G i j) →
    Flow.crossing W p ≤ σ * Nat.card V → (ℓ : ℝ) ≤ σ * Nat.card V →
    1 ≤ ℓ → (∀ t, (ℓ : ℝ) < Flow.weight W p t → (H : ℝ) * ℓ ≤ Flow.weight W p t) →
    Components (Flow.above W p ℓ) g → Imbalance (p.map g) (K ^ 2 * ℓ) →
    budget K (K ^ 2) * ℓ < Fintype.card V → Hamiltonian (virtual G (p.map g)) →
    ∃ F, Forest F ∧ Contains G F ∧ Balanced p F ∧ Wired p F ∧ arcCount F ≤ η * Nat.card V

theorem repair (K : ℕ) (C κ : ℝ) (hc : 0 ≤ C) (hk : 0 < κ) (h1 : κ ≤ 1) :
    ∃ H : ℕ, 1 < H ∧ ∀ η : ℝ, 0 < η → ∃ σ, 0 < σ ∧ Repair K H C κ η σ := by
  let s := K ^ 2
  let b := budget K s
  let B := (2 * b + 3 * s + 1 : ℝ)
  obtain ⟨a,ha⟩ := exists_nat_gt (2 / κ)
  have ac := (div_lt_iff₀ hk).mp ha
  let R := K * (1 + 2 * a)
  have bp : 0 < B := by unfold B; positivity
  have b0 : B ≤ coeff B s R s := coeff_mono bp.le s R (Nat.zero_le _)
  obtain ⟨H,high,hh,separate⟩ := choose_separation (bp.trans_le b0) hc hk s K R (2 * B)
  refine ⟨H,hh,?_⟩
  intro η eta
  obtain ⟨σ,sep,goal⟩ := separate η eta
  refine ⟨σ,sep.sparse,?_⟩
  intro V I _ _ _ W p G ℓ g card unif light legal pos off cap hℓ gap components imb enough tour
  have hs : Fintype.card (I × I) ≤ s := by
    rw [Fintype.card_prod]; unfold s; rw [pow_two]; exact Nat.mul_le_mul card card
  obtain ⟨J,hj⟩ := thin card imb (scaled_budget K ℓ hℓ) enough tour
  have le : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have init : ((2 * (b * ℓ) + 3 * s : ℕ) : ℝ) ≤ B * ℓ := by
    unfold B
    push_cast
    linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg s)]
  have fst : 2 * ((2 * (b * ℓ) + 3 * s : ℕ) : ℝ) < (H : ℝ) * ℓ := by
    linarith [mul_lt_mul_of_pos_right high (by linarith : (0 : ℝ) < ℓ)]
  obtain ⟨F,Z,hf,act,bal,maxF,sz,prot⟩ := protected_start unif legal pos hs
    (by linarith : (0 : ℝ) < ℓ) gap fst components hj
  have maxZ := (Nat.cast_le.mpr sz : (Z.card : ℝ) ≤ _).trans init
  have maxF' : arcCount F ≤ coeff B s R 0 * ℓ := by
    have le' : (b * ℓ : ℕ) + s ≤ 2 * (b * ℓ) + 3 * s := by omega
    rw [coeff]
    exact maxF.trans ((Nat.cast_add (b * ℓ) s).symm.le.trans ((Nat.cast_le.mpr le').trans init))
  exact levels unif light (fun i hp => legal.1 _ (pos i i hp)) pos Nat.card_pos h1 card hs ac
    (show K * (1 + 2 * a) ≤ R from le_rfl) bp.le sep goal off s 0
    ((card_le_univ _).trans hs) (by omega) le cap gap components hf act bal prot.wired
    maxF' (maxZ.trans (mul_le_mul_of_nonneg_right b0 (Nat.cast_nonneg _)))

end DenseHC.Factor
