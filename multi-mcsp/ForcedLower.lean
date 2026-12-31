module

public import HardCommon
public import BudgetFiber

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Multi.BudgetPins Multi.ParityEdges Multi.QueryTail Multi.TwistedLadder
open Multi.LadderRounding

abbrev BudgetForest (p : ℕ → ℕ) := ∀ j, List (QueryTree (dyadic j).b (p j))

variable {u p : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u) (bs : BudgetForest p)
    (decode : ℕ → List Bool → ℕ)

def ExactVariable : Prop := ∀ᶠ j in atTop, ∀ x,
  Fits {out j x} (decode j (output ((bs j).map compileTree) x)) ↔
    ∃ S, IsVertexCover (dyadic j) x S ∧ S.card ≤ (dyadic j).n / 2

private theorem spare {b t p v s : ℕ} (hp : 1 ≤ p) (ht : 2 ≤ t) (hv : v ≤ t)
    (scale : 256*p*t*(s+1) ≤ b) : p + p*v ≤ b ∧ v ≤ b ∧
    ∀ price, b - p*v ≤ 113*p*t*(price+1) → s < price := by
  have pt := Nat.le_mul_of_pos_right p (by omega : 0 < t)
  have vt := hv.trans (Nat.le_mul_of_pos_left t hp)
  have pv := Nat.mul_le_mul_left p hv
  have base : p*t ≤ p*t*(s+1) := Nat.le_mul_of_pos_right (p*t) (Nat.succ_pos s)
  rw [mul_assoc 256 p t,mul_assoc 256] at scale
  refine ⟨by omega,by omega,?_⟩
  intro price low
  by_contra! le
  have h : p*t*(price+1) ≤ p*t*(s+1) := Nat.mul_le_mul_left (p*t) (Nat.succ_le_succ le)
  rw [mul_assoc 113 p t,mul_assoc 113] at low
  omega

/-- The budget is evaluated at the very transcript constructed by forceBudget,
    not at an existentially chosen high-cost graph. This holds for any decoder. -/
theorem forced_threshold (hC : 2 ≤ C) (small : Narrow C u)
    (good : ExactVariable out bs decode) (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3)) (rows : AdaptiveRows out p) :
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
  filter_upwards [band,queries,good,reindex_adaptive out small rows,
    gain (fractionConstant_pos C) he 1 queries] with j hj hp correct trees high
  obtain ⟨pb,ht,ut,vt,bt,_,scale⟩ := hj
  obtain ⟨room,vb,large⟩ := spare hp.1 ht vt scale
  obtain ⟨hu,ts,hts⟩ := trees
  have realize (x : Cube (dyadic j).b) : output ((ts.map (compileEdgeORTree (dyadic j))).map compileTree) x =
      LadderConsequences.encodeScalarOutput hu 0 (out j x,Fin.elim0) := by
    rw [output_compileTree,List.map_map]
    simpa only [Function.comp_def,evalTree_compileEdgeORTree,answer] using hts x
  have low := forced_scalar_cost hp.1 hu ut bt (ts.map (compileEdgeORTree (dyadic j))) (bs j)
    room (decode j) (out j) realize (fun x => (correct x).trans (cover_test j x))
  rw [pow_one,mul_div_assoc] at high
  have one := hp.1
  exact ⟨pb,vb,by omega,(Nat.floor_mono high).trans (large _ low.1).le⟩

end Multi.Hard
