module

public import PromiseExtractionSharp

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Filter ParityReset MajoritySeed PromiseGuard PromiseGuard.Annulus
open scoped Classical

/-- The true minimum degree of the unreset seed, not an upper bound on
its selector degree, determines its logarithmic loss. -/
lemma seed_log_window {G : ℕ} (C : Code G) (h : Good G) (small : rate G ≤ 1/100)
    (large : 230400000*multiplier ≤ G) :
    G ≤ Nat.log 2 C.D ∧ Nat.log 2 C.D ≤ 2*G+7 := by
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^G by positivity)
    calc
      2^G*2^G = 4^G := by rw [← mul_pow,show (2:ℕ)*2 = 4 by decide]
      _ ≤ 230400000*multiplier*C.D := actual_depth h C
      _ ≤ 2^G*C.D := Nat.mul_le_mul_right _ (large.trans Nat.lt_two_pow_self.le)
  · have cap : C.D ≤ 2^(2*G+7) := by
      rw [pow_add,pow_mul]
      change C.D ≤ 4^G*128
      have d := C.physical_cost h small
      have a := good_d h
      omega
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) cap

private lemma enumerated_cap {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (F : Fintype (Blocks J)) (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    price (actual g) f ≤ multiplier*(occupied (actual g)).card*
      @degree _ _ _ F (blocks J) (composition f g) := by
  rw [Subsingleton.elim F (inferInstance : Fintype (Blocks J))]
  exact reverse_weighted f g both

private lemma seed_log_upper {G : ℕ} (C : Code G) (h : Good G) (lo : G ≤ Nat.log 2 C.D) :
    C.W ≤ multiplier*(Nat.log 2 C.D+2)*C.D := by
  have bound : C.W ≤ multiplier*(occupied (actual (majorityList G))).card*C.D :=
    enumerated_cap inferInstance C.outerSeed (majorityList G) inner_both
  have count := (seed_bins h).trans (lo.trans (Nat.le_add_right _ 2))
  exact bound.trans (Nat.mul_le_mul_right C.D (Nat.mul_le_mul_left multiplier count))

private lemma seed_log_lower {G : ℕ} (C : Code G) (h : Good G) (small : rate G ≤ 1/100)
    (hi : Nat.log 2 C.D ≤ 2*G+7) (nine : 9 ≤ G) :
    (Nat.log 2 C.D+2)*C.D ≤ 66355200000*C.W := by
  calc
    _ ≤ (3*G)*C.D := Nat.mul_le_mul_right _ (by omega)
    _ = 3*(G*C.D) := Nat.mul_assoc _ _ _
    _ ≤ 3*(22118400000*C.W) := Nat.mul_le_mul_left _ (C.seed_ratio h small)
    _ = _ := by rw [← Nat.mul_assoc]

/-- Sharp logarithmic reverse comparison for partial outer promises and
nonconstant total inner functions. Both bounds use the physical minimum
and the actual bounded inner degrees. The instances have unbounded D. -/
theorem sharp_log_seed : ∀ᶠ G : ℕ in atTop, ∃ C : Code G,
    Unbounded.Nonconstant C.outerSeed ∧ Defined (majorityList G) ∧
    (∀ i, Unbounded.Nonconstant (majorityList G i)) ∧
    wildcard C.outerSeed (majorityList G) = composition C.outerSeed (majorityList G) ∧
    0 < C.D ∧ G ≤ Nat.log 2 C.D ∧ Nat.log 2 C.D ≤ 2*G+7 ∧
    (Nat.log 2 C.D+2)*C.D ≤ 66355200000*C.W ∧
    C.W ≤ multiplier*(Nat.log 2 C.D+2)*C.D := by
  filter_upwards [eventually_precise, eventually_ge_atTop (230400000*multiplier),
    eventually_ge_atTop 9] with G e large nine
  obtain ⟨C⟩ := code_exists e.1
  obtain ⟨lo,hi⟩ := seed_log_window C e.1 e.2 large
  exact ⟨C,C.both_outer e.1,inner_defined,inner_both,forced _ _ inner_defined,
    C.D_pos e.1,lo,hi,seed_log_lower C e.1 e.2 hi nine,seed_log_upper C e.1 lo⟩

end PartialComposition.BinExtraction
