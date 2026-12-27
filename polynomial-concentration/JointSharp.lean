module

public import JointSharpMovement

@[expose] public section
noncomputable section
namespace JointSharp
open Finset Layer JumpCharge

variable {N k : ℕ} {p ε r : ℝ}

theorem rounding (hp : 0 < p) (hp' : p ≤ 1) :
    let N := ⌈1/(2*p)⌉₊
    0 < N ∧ p/3 ≤ 1/(2*(N:ℝ)) ∧ 1/(2*(N:ℝ)) ≤ p := by
  intro N
  have he : 1/(2*p) ≤ (N:ℝ) := Nat.le_ceil _
  have ht : (N:ℝ) < 1/(2*p)+1 := Nat.ceil_lt_add_one (by positivity)
  have hn : (0:ℝ) < N := lt_of_lt_of_le (by positivity) he
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have h := (div_le_iff₀ (by positivity)).mp he
  have h' := (lt_div_iff₀ (by positivity : 0 < 2*p)).mp (show (N:ℝ)-1 < 1/(2*p) by linarith)
  exact ⟨Nat.cast_pos.mp hn,by linarith,by linarith⟩

private theorem comparison (hN : 0 < N) (hp : 0 < p) (hs : p/3 ≤ 1/(2*(N:ℝ)))
    (k : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    min 1 (a * Real.sqrt (((k:ℝ)+1)*p)) ≤ 2 * min 1 (a * rate N (min k (2*N))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine le_min ((min_le_left ..).trans (by norm_num)) ?_
  rcases le_total k (2*N) with hk|hk
  · rw [min_eq_left hk]
    have ht : Real.sqrt (((k:ℝ)+1)*p) ≤ 2 * rate N k := by
      have hr := rate_pos hN k
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,rate,Real.sq_sqrt (by positivity)]
      have h : p ≤ 4*(1/(2*(N:ℝ))) := by linarith
      exact (mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℝ)+1 by positivity)).trans_eq (by ring)
    refine (min_le_right ..).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ a)]
  · rw [min_eq_right hk]
    have ht : 1 ≤ rate N (2*N) := by
      rw [rate,Real.le_sqrt (by norm_num) (by positivity),le_div_iff₀ (by positivity)]
      push_cast; linarith
    exact (min_le_left ..).trans (by linarith [one_le_mul_of_one_le_of_one_le ha ht])

/-- One weight and one mask law work simultaneously for every radius and
    movement threshold. The lower bounds use the requested `p`, not the
    smaller actual inclusion probability. -/
theorem prescribed (hp : 0 < p) (hp' : p ≤ 1) (k : ℕ) :
    let N := ⌈1/(2*p)⌉₊
    let I := Fin (2*N)
    let W := weight (I := I) N (min k (2*N))
    let w := fun x => ‖W x‖^2
    0 < N ∧ Poly univ k W ∧ W ≠ 0 ∧ Poly univ 1 (signs (I := I)) ∧ Poly univ 1 (shifted (I := I)) ∧
    Move.Mask (single (I := I)) p ∧
    (∀ (x : Cube I) i, p/3 ≤ ∑ H, if i ∈ H then single x H else 0) ∧
    (∀ h : ℝ, 0 ≤ h → min 1 ((1+h)*Real.sqrt (((k:ℝ)+1)*p)) ≤ 384 * prob signs h W) ∧
    min 1 (Real.sqrt (((k:ℝ)+1)*p)) ≤ 768 * Move.weighted W (fun x =>
      if (2*(N:ℝ)) ≤ Move.localSum signs univ x then 1 else 0) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      min 1 (Real.sqrt (((k:ℝ)+1)*p)/ε) ≤ 768 * maskProb w single (liveMove signs ε) ∧
      min 1 (Real.sqrt (((k:ℝ)+1)*p)/ε) ≤ 1536 * maskProb w single (fun x H => Move.liveCost signs ε H x)) ∧
    (∀ r : ℝ, 0 ≤ r → min 1 ((1+r)*Real.sqrt (((k:ℝ)+1)*p)) ≤
      768 * maskProb w single (modal shifted r)) := by
  intro N I W w
  obtain ⟨hN,hs,ht⟩ := rounding hp hp'
  change 0 < N at hN
  have hn : Fintype.card I = 2*N := Fintype.card_fin _
  have hc : (Fintype.card I:ℝ) = 2*N := by exact_mod_cast hn
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; omega)
  have hk := min_le_right k (2*N)
  refine ⟨hN,(degree _ _).mono (min_le_left ..),nonzero hn hk,signs_poly I,shifted_poly I,
    ⟨mask.nonneg,mask.total,mask.outside,?_⟩,?_,?_,?_,?_,?_⟩
  · intro x i; rw [marginal,hc]; exact ht
  · intro x i; rw [marginal,hc]; exact hs
  · intro h hh
    refine (comparison hN hp hs k (show 1 ≤ 1+h by linarith)).trans ?_
    unfold W; linarith only [band hn hN hk hh]
  · have hl := local_tail hn hN hk
    rw [hc] at hl
    have ha := comparison hN hp hs k (le_refl (1:ℝ))
    simp only [one_mul] at ha
    refine ha.trans ?_
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by unfold W; linarith only [hl])
  · intro ε hε hε'
    have ha := comparison hN hp hs k (show 1 ≤ 1/ε from (le_div_iff₀ hε).mpr (by linarith))
    simp only [one_div,inv_mul_eq_div] at ha
    constructor
    · exact ha.trans (by unfold w W; linarith only [movement hn hN hk hε hε'])
    · exact ha.trans (by unfold w W; linarith only [capped_cost hn hN hk hε hε'])
  · intro r hr
    refine (comparison hN hp hs k (show 1 ≤ 1+r by linarith)).trans ?_
    unfold w W; linarith only [modal_restriction hn hN hk hr]

end JointSharp
#check JointSharp.mass_bounds
#check JointSharp.degree
#check JointSharp.nonzero
#check JointSharp.parseval
#check JointSharp.center
#check JointSharp.on_band
#check JointSharp.band
#check JointSharp.mask
#check JointSharp.marginal
#check JointSharp.at_zero
#check JointSharp.live_flip
#check JointSharp.mean
#check JointSharp.sigma
#check JointSharp.modal_half
#check JointSharp.rounding
#check JointSharp.local_tail
#check JointSharp.movement
#check JointSharp.capped_cost
#check JointSharp.modal_restriction
#check JointSharp.prescribed
#print axioms JointSharp.mass_bounds
#print axioms JointSharp.degree
#print axioms JointSharp.nonzero
#print axioms JointSharp.parseval
#print axioms JointSharp.center
#print axioms JointSharp.on_band
#print axioms JointSharp.band
#print axioms JointSharp.mask
#print axioms JointSharp.marginal
#print axioms JointSharp.at_zero
#print axioms JointSharp.live_flip
#print axioms JointSharp.mean
#print axioms JointSharp.sigma
#print axioms JointSharp.modal_half
#print axioms JointSharp.rounding
#print axioms JointSharp.local_tail
#print axioms JointSharp.movement
#print axioms JointSharp.capped_cost
#print axioms JointSharp.modal_restriction
#print axioms JointSharp.prescribed
