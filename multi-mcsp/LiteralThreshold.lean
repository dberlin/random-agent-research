module

public import LiteralRows
public import ForcedConsequence

@[expose] public section
noncomputable section
namespace Multi.Hard.Literals
open Filter Multi.BudgetPins Multi.QueryTail Multi.LadderRounding Multi.ParityEdges

variable {u p B : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u) (bs : BudgetForest p)
    (decode : ℕ → List Bool → ℕ)

private theorem spare {b t p v s : ℕ} (hp : 1 ≤ p) (ht : 2 ≤ t) (hv : v ≤ t)
    (scale : 256*p*t*(s+1) ≤ b) : p*v < b ∧ v ≤ b ∧ p + p*v ≤ b ∧
    ∀ price, b - p*v ≤ 113*p*t*(price+1) → s < price := by
  have pt := Nat.le_mul_of_pos_right p (by omega : 0 < t)
  have vt := hv.trans (Nat.le_mul_of_pos_left t hp)
  have pv := Nat.mul_le_mul_left p hv
  have base : p*t ≤ p*t*(s+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
  rw [mul_assoc 256 p t,mul_assoc 256] at scale
  refine ⟨by omega,by omega,by omega,?_⟩
  intro price low
  by_contra! le
  have h : b - p*v ≤ 113*p*t*(s+1) :=
    low.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right le 1))
  rw [mul_assoc 113 p t,mul_assoc 113] at h
  omega

/-- The counting argument uses QueryTree for *both* row sets, including
    when literal disjunctions are not realizable by induced edge tests. -/
theorem threshold (hC : 2 ≤ C) (small : Narrow C u) (good : ExactVariable out bs decode)
    (he : 0 < ε) (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3)) (rows : Rows out p) :
    ∀ᶠ j in atTop, p j ≤ (dyadic j).b ∧ (bs j).length ≤ (dyadic j).b ∧
      p j * (bs j).length < (dyadic j).b ∧
      ⌊((dyadic j).n:ℝ)^(ε/2)⌋₊ ≤ decode j (forceBudget (blank _) (bs j)).2 := by
  have linear : ∀ᶠ j in atTop, (1/2:ℝ) * (dyadic j).n ≤ (dyadic j).b ∧
      (dyadic j).b ≤ C * (dyadic j).n := by
    refine .of_forall fun j => ⟨(half_size j).le,?_⟩
    exact (show (dyadic j).b ≤ (dyadic j).n by have := (dyadic j).n_eq; omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have band := adaptive_schedule (u := u) (v := fun j => (bs j).length) unbounded he
    (by norm_num : (0:ℝ) < 1/2) hC linear queries (by
      filter_upwards [narrow_log small,width] with j hu hv
      exact ⟨hu.1,by rw [log_size]; exact_mod_cast hv⟩)
  filter_upwards [band,queries,good,ordered out small rows,gain (fractionConstant_pos C) he 1 queries]
    with j hj hp correct trees high
  obtain ⟨pb,ht,ut,vt,bt,_,scale⟩ := hj
  obtain ⟨free,vb,room,large⟩ := spare hp.1 ht vt scale
  obtain ⟨hu,ts,hts⟩ := trees
  have low := forced_scalar_cost hp.1 hu ut bt ts (bs j) room (decode j) (out j)
    (fun x => (output_compileTree ts x).trans (hts x)) (fun x => (correct x).trans (cover_test j x))
  rw [pow_one,mul_div_assoc] at high
  exact ⟨pb,vb,free,(Nat.floor_mono high).trans (large _ low.1).le⟩

/-- The empty forest gives a lower bound on the *common* budget itself,
    independently of any choice or accessibility of a budget printer. -/
theorem common_threshold (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    (he : 0 < ε) (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (rows : Rows out p) : ∀ᶠ j in atTop, ⌊((dyadic j).n:ℝ)^(ε/2)⌋₊ ≤ B j :=
  (threshold out (p := p) (fun _ => []) (fun j _ => B j) hC small good he queries
    (.of_forall fun _ => Nat.zero_le _) rows).mono fun _ h => h.2.2.2

theorem adaptive_E (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    (uniform : Uniform out) (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (rows : Rows out p) : HardInE :=
  common_hardness out hC small good uniform (half_pos he)
    (common_threshold out hC small good he queries rows)

end Multi.Hard.Literals
