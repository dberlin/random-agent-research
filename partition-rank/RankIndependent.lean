module

public import RankParallel

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Coins GraphWitness Real

universe w
variable {I X F σ : Type*} [Field F] [Fintype I] [Nontrivial I] [Fintype X] [Fintype σ]

def rounds (ρ : ℝ) := ⌈ρ⁻¹⌉₊

theorem rounds_le {ρ : ℝ} (hρ : 0 < ρ) : 1/(2:ℝ)^rounds ρ ≤ ρ := by
  rw [one_div,inv_le_comm₀ (by positivity) hρ]
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast (Nat.lt_two_pow_self (n := rounds ρ)).le

def independentFraction (A : ℕ → ℕ) (b d : ℕ) (ρ : ℝ) :=
  gain b d (d*rounds ρ) / plainLoss A d

def independentCutoff (A : ℕ → ℕ) (b d : ℕ) (ρ : ℝ) :=
  (2*((d*rounds ρ:ℕ):ℝ)+1) / independentFraction A b d ρ

theorem independentFraction_pos (A : ℕ → ℕ) (b d : ℕ) (ρ : ℝ) : 0 < independentFraction A b d ρ :=
  div_pos (gain_pos _ _ _) (by unfold plainLoss; positivity)

theorem independentCutoff_pos (A : ℕ → ℕ) (b d : ℕ) (ρ : ℝ) : 0 < independentCutoff A b d ρ :=
  div_pos (by positivity) (independentFraction_pos _ _ _ _)

theorem Coins.Rare.precompose {Ω Ψ : Type*} {fo : Fintype Ω} {fp : Fintype Ψ}
    {P : Ω → Prop} {Q : Ψ → Prop} {δ : ℝ} (h : Rare P δ) (e : Ψ ≃ Ω)
    (sub : ∀ z, Q z → P (e z)) : Rare Q δ := by
  have he : Rare (fun z => P (e z)) δ := by
    unfold Rare
    rw [Equiv.sum_comp e (fun z => bit (P z)),Fintype.card_congr e]
    exact h
  exact he.mono sub le_rfl

private theorem independent_core {A : ℕ → ℕ} (cy : Stability.{w} A I X ∨ Infinite F)
    (T : (I → X) → MvPolynomial σ F) (b : ℕ) (hd : ∀ x, (T x).totalDegree ≤ b)
    (ρ : ℝ) (hp : 0 < ρ) (p : I × X → ℝ) (low : ∀ y, ρ ≤ p y) (top : ∀ y, p y ≤ 1)
    (H : ℝ) (hH : independentCutoff A b (Fintype.card I) ρ * ((Fintype.card σ:ℝ)+1) ≤ H) :
    independent p (IndependentFailure.{w} T H (independentFraction A b (Fintype.card I) ρ)) ≤
      exp (-(independentFraction A b (Fintype.card I) ρ * H)) := by
  let a := rounds ρ
  let d := Fintype.card I
  let E := I × Fin a
  let l : E → I := Prod.fst
  choose g hg using fun i : I => exists_ne i
  let r : E → I := g ∘ l
  have ne (e) : l e ≠ r e := (hg _).symm
  let c := independentFraction A b d ρ
  let L := plainLoss A d
  let failure := IndependentFailure.{w} T H c
  have pos : 0 < c := independentFraction_pos _ _ _ _
  have size : Fintype.card E = d*a := by simp [E,d]
  apply (independent_mono (p := fun _ => 1/(2:ℝ)^a) failure (independent_down _ _ _)
    (fun _ => by positivity) (fun i => (rounds_le hp).trans (low i)) top).trans
  apply independent_uniform (outgoing a) _ (outgoing_law a)
  have degree (x) : (tagged T x).totalDegree ≤ b := by
    unfold tagged pad; split; exact hd _; simp
  have bound : (2*(Fintype.card E:ℝ)+1)*((Fintype.card σ:ℝ)+1) ≤
      gain b d (Fintype.card E) * (H / L) := by
    rw [size,← mul_div_assoc,← div_mul_eq_mul_div]
    change _ ≤ c*H
    rw [mul_comm c,← div_le_iff₀ pos,← div_mul_eq_mul_div]
    exact hH
  have h := many_edges.{w} l r ne (tagged T) b degree _ bound
  let e : (I × X → E → Bool) ≃ (E → I × X → Bool) :=
    ⟨fun f j y => f y j,fun f y j => f j y,fun _ => rfl,fun _ => rfl⟩
  have eq : gain b d (Fintype.card E) * (H / L) = c*H := by
    rw [size,← mul_div_assoc,← div_mul_eq_mul_div]; rfl
  rw [show gain b (Fintype.card I) (Fintype.card E) * (H / L) = c*H from eq,size] at h
  refine @Coins.Rare.precompose _ _ _ _ _ _ _ h e ?_
  intro z bad
  have sub (i x) (hx : (i,x) ∈ sample l r (e z) i) : outgoing a (i,x) (z (i,x)) = true :=
    decide_eq_true (fun j => (hx (i,j)).1 rfl)
  rcases cy with cy|inf
  · exact lift_independent cy l r ne T (fun y => outgoing a y (z y)) (e z) sub H
      (gain b d (d*a)) (gain_pos _ _ _).le bad
  obtain ⟨K,inst,ψ,n,high,fit,short⟩ := bad
  let φ := ψ.comp MvPolynomial.C
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from Nat.succ_pos _)
  refine ⟨K,inst,Infinite.of_injective φ φ.injective,ψ,n,?_⟩
  rw [tag_map]
  have lb := (untag ne (essential_spec l r (tagged (ψ ∘ T)))).ordinary_le
  have le : (ordinary (ψ ∘ T):ℝ) / L ≤ essential l r (tagged (ψ ∘ T)) :=
    (div_le_self (Nat.cast_nonneg _) hl).trans (by exact_mod_cast lb)
  refine ⟨(div_le_div_of_nonneg_right high (zero_le_one.trans hl)).trans le,tag_fit fit sub,short.trans_le ?_⟩
  change gain b d (d*a) / L * _ ≤ _
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left le (gain_pos _ _ _).le

/-- Arbitrary independent retention probabilities, simultaneously for
all parameter values over all extensions. Only full-tensor stability is
needed for finite evaluation fields; the graph comparison is not used. -/
theorem independent_sampling {A : ℕ → ℕ} (cy : Stability.{w} A I X)
    (T : (I → X) → MvPolynomial σ F) (b : ℕ) (hd : ∀ x, (T x).totalDegree ≤ b)
    (ρ : ℝ) (hp : 0 < ρ) (p : I × X → ℝ) (low : ∀ y, ρ ≤ p y) (top : ∀ y, p y ≤ 1)
    (H : ℝ) (hH : independentCutoff A b (Fintype.card I) ρ * ((Fintype.card σ:ℝ)+1) ≤ H) :
    independent p (IndependentFailure.{w} T H (independentFraction A b (Fintype.card I) ρ)) ≤
      exp (-(independentFraction A b (Fintype.card I) ρ * H)) :=
  independent_core (Or.inl cy) T b hd ρ hp p low top H hH

theorem independent_infinite [Infinite F]
    (T : (I → X) → MvPolynomial σ F) (b : ℕ) (hd : ∀ x, (T x).totalDegree ≤ b)
    (ρ : ℝ) (hp : 0 < ρ) (p : I × X → ℝ) (low : ∀ y, ρ ≤ p y) (top : ∀ y, p y ≤ 1)
    (H : ℝ) (hH : independentCutoff 0 b (Fintype.card I) ρ * ((Fintype.card σ:ℝ)+1) ≤ H) :
    independent p (IndependentFailure.{w} T H (independentFraction 0 b (Fintype.card I) ρ)) ≤
      exp (-(independentFraction 0 b (Fintype.card I) ρ * H)) :=
  independent_core (A := 0) (Or.inr inferInstance) T b hd ρ hp p low top H hH

end PartitionRank
end
