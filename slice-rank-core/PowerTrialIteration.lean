module

public import PowerTrialPrice

/-! Dyadic iteration with a fixed list penalty. The surviving tensor,
not a family of separately minimized boxes, is the recursive input. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset ListPack

variable {I J K L F : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type}
  (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)

def jointlyValid (p : ∀ j, Y j) (x : ∀ i, X i) :=
  Valid H.Adj a x ∧ Valid G.Adj b p ∧ ∀ i j, C i j → a i (x i) ≠ b j (p j)

variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  (T : (∀ j, Y j) → (∀ i, X i) → F) (s E : ℝ)

abbrev full := trialMaximum H G C a b T s (weight E) (fun _ => univ)

def priceFactor (k t : ℕ) (u h ε : ℝ) :=
  roundPrice k t (capRate u ε k) (pivotRate (1+1/u) h k)

variable {H G C a b T s E} {u h ε : ℝ}

theorem maximum_nonnegative (hs : 1 < s) (hE : 0 ≤ E) (D : ∀ i, Finset (X i)) :
    0 ≤ trialMaximum H G C a b T s (weight E) D := by
  obtain ⟨S,Q,_,eq⟩ := trial_max_attained H G C a b T s (weight E) D
  rw [← eq]
  exact energy_nonneg hs (multiplier_pos (show 0 < weight E by unfold weight; positivity)) _

variable [Nonempty I] [Fintype K] [Nonempty K]

private theorem dyadic (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
    (b : ∀ j, Y j → L) (c : I → K) (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (hu : 1 ≤ u) (hE : 0 ≤ E) (he : 0 < ε) (he' : ε < 1) (hh : 0 < h)
    (cut : Fintype.card I*h ≤ 1/8 ∨ (1+1/u = 2 ∧ Fintype.card I*h ≤ 1/4))
    (tol : ε ≤ colourTolerance (1+1/u) (Fintype.card K * (Fintype.card (Stage.Index J) : ℝ)))
    (n : ℕ) (a : ∀ i, X i → L) (inj : ∀ i, Function.Injective (a i))
    (T : (∀ j, Y j) → (∀ i, X i) → F) (budget : full H G C a b T (1+1/u) E ≤ E)
    (small : ((Fintype.card I : ℝ)+1)^((1+1/u)-1)*full H G C a b T (1+1/u) E < 2^n) :
    ∃ (W : (∀ j, Y j) → (∀ i, X i) → F) (m : ℕ), (∀ p x, jointlyValid H G C a b p x → W p x = T p x) ∧ Shared W m ∧
      (m : ℝ) ≤ 2*priceFactor (Fintype.card I) (Fintype.card J) u h ε * full H G C a b T (1+1/u) E := by
  have hs : 1 < 1+1/u := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have up : 0 < u := by linarith
  have hs' : 1+1/u ≤ 2 := by linarith only [(div_le_one up).mpr hu]
  have hp : 0 < weight E := by unfold weight; positivity
  have hl : weight E ≤ 1 := (div_le_one (by positivity : 0 < 16*(1+E))).mpr (by linarith)
  induction n generalizing X with
  | zero =>
    rw [pow_zero] at small
    have hz : full H G C a b T (1+1/u) E = 0 := le_antisymm
      (le_of_not_gt fun pos => small.not_ge (trial_max_floor hs hp hl pos))
      (maximum_nonnegative hs hE _)
    refine ⟨0,0,?_,?_,?_⟩
    · intro p x valid
      exact (trial_vanishes hs hp hl hz.le (fun _ => mem_univ _) valid.1 valid.2.1 valid.2.2).symm
    · exact ⟨Fin.elim0,fun _ _ => 0,fun _ => ⟨fun _ _ => 0,fun _ _ _ _ => rfl,by simp⟩⟩
    · rw [hz,mul_zero,Nat.cast_zero]
  | succ n ih =>
    let draw : ∀ B, Stage H G C a b T c (1+1/u) E h ε
        (fun A => listCap u ε A (Fintype.card I)) B := fun B => Classical.choice (trial_exists H G C a b T c (surviving a B)
      proper hu hE he he' hh)
    have half := Stage.residual_half draw hs hs' hE budget proper hh cut tol
    let N := Stage.finalSide draw
    let a' := fun i (x : N i) => a i x.val
    have inj' : ∀ i, Function.Injective (a' i) := fun i => (inj i).comp Subtype.val_injective
    have size : ((Fintype.card I : ℝ)+1)^((1+1/u)-1)*
        full H G C a' b (Stage.residual draw) (1+1/u) E < 2^n := by
      refine (mul_le_mul_of_nonneg_left half (by positivity)).trans_lt ?_
      rw [← mul_div_assoc,div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),← pow_succ]
      exact small
    have budget' : full H G C a' b (Stage.residual draw) (1+1/u) E ≤ E :=
      half.trans ((half_le_self (maximum_nonnegative hs hE _)).trans budget)
    obtain ⟨U,m,agree,hu',recost⟩ := ih a' inj' (Stage.residual draw) budget' size
    obtain ⟨W,good,covered⟩ := Stage.restore draw (jointlyValid H G C a b) hu' agree
    have cap := Stage.price draw hs hh proper
      (show 0 ≤ capRate u ε (Fintype.card I) by unfold capRate; positivity)
      (Stage.maximum_le draw) (fun i => cap_rate hu he (maximum_nonnegative hs hE _)
        (fun pos => trial_max_floor hs hp hl pos)) inj
    have nn : 0 ≤ priceFactor (Fintype.card I) (Fintype.card J) u h ε := by
      unfold priceFactor roundPrice capRate pivotRate
      positivity
    have hrec := recost.trans (mul_le_mul_of_nonneg_left half (mul_nonneg zero_le_two nn))
    refine ⟨W,_,good,covered,?_⟩
    rw [Nat.add_assoc,Nat.cast_add]
    refine (add_le_add hrec cap).trans ?_
    change 2 * priceFactor (Fintype.card I) (Fintype.card J) u h ε *
      (full H G C a b T (1+1/u) E / 2) + priceFactor (Fintype.card I) (Fintype.card J) u h ε *
      full H G C a b T (1+1/u) E ≤ _
    exact le_of_eq (by ring)

theorem complete (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
    (a : ∀ i, X i → L) (b : ∀ j, Y j → L) (inj : ∀ i, Function.Injective (a i))
    (c : I → K) (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (hu : 1 ≤ u) (he : 0 < ε) (he' : ε < 1) (hh : 0 < h)
    (cut : Fintype.card I*h ≤ 1/8 ∨ (1+1/u = 2 ∧ Fintype.card I*h ≤ 1/4))
    (tol : ε ≤ colourTolerance (1+1/u) (Fintype.card K * (Fintype.card (Stage.Index J) : ℝ)))
    {r : ℕ} (bound : BoxBound H G C a b T r) :
    ∃ (W : (∀ j, Y j) → (∀ i, X i) → F) (m : ℕ),
      (∀ p x, jointlyValid H G C a b p x → W p x = T p x) ∧ Shared W m ∧
      (m : ℝ) ≤ 2*priceFactor (Fintype.card I) (Fintype.card J) u h ε * (tau G b * r) := by
  let E := tau G b * (r : ℝ)
  have hE : 0 ≤ E := mul_nonneg (tau_nonneg G b) (Nat.cast_nonneg _)
  have up : 0 < u := by linarith
  have hs : 1 < 1+1/u := lt_add_of_pos_right _ (one_div_pos.mpr up)
  have hp : 0 < weight E := by unfold weight; positivity
  have budget : full H G C a b T (1+1/u) E ≤ E := trial_max_le hs hp bound
  obtain ⟨n,small⟩ := pow_unbounded_of_one_lt
    (((Fintype.card I : ℝ)+1)^((1+1/u)-1)*full H G C a b T (1+1/u) E) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨W,m,good,decomp,cost⟩ := dyadic H G C b c proper hu hE he he' hh cut tol n a inj T budget small
  refine ⟨W,m,good,decomp,cost.trans (mul_le_mul_of_nonneg_left budget ?_)⟩
  unfold priceFactor roundPrice capRate pivotRate
  positivity

#print axioms maximum_nonnegative
#print axioms complete
end SliceCore.TensorTransport.Power.Passive
