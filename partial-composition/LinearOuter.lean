module
public import SignedRepair
public import PromiseBoost
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Filter Topology
open scoped Classical
noncomputable section

private theorem small_price (m : ℕ) : ∃ η : ℝ, 0 < η ∧ (1+17*η)^m ≤ 2 := by
  have cont : ContinuousAt (fun t : ℝ => (1+17*t)^m) 0 := by fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, (1+17*t)^m < 2 :=
    (cont.eventually_lt (continuousAt_const (y:=(2:ℝ))) (by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and near).exists
  exact ⟨t,ht,h.le⟩

private theorem bounded_card {I : Type} [Fintype I] (f : Promise (Cube I)) :
    bdeg f ≤ Fintype.card I := by
  obtain ⟨p,_,bound,good⟩ := optimal (ordinary I) f
  exact minimum (p:=p) ⟨exactDegree _ p,bound,good⟩

/-- No totality or global boundedness hypothesis. Both constants are uniform
in the two dimensions and the two promises, for each fixed density. -/
theorem linear_outer (K : ℕ) : ∃ C : ℕ, 0 < C ∧
    ∀ (I B : Type) [Fintype I] [Fintype B] (f : Promise (Cube I)) (g : Promise (Cube B)),
    Fintype.card I ≤ K * udeg (ordinary I) f (1/3) →
    udeg (ordinary I) f (1/3) * udeg (ordinary B) g (1/3) ≤
      C * udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3) ∧
    udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3) ≤
      C * (udeg (ordinary I) f (1/3) * udeg (ordinary B) g (1/3)) := by
  obtain ⟨M,mpos,outer⟩ := promise_boost (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨η,pos,small⟩ := small_price (K*M*2)
  let δ := 2 / (1+η+1)
  have lo : 0 < δ := by unfold δ; positivity
  have hi : δ < 1 := (div_lt_one (by positivity : 0 < 1+η+1)).mpr (by linarith)
  have price : 2 ≤ δ * (1+η+1) := (div_mul_cancel₀ _ (by positivity : 1+η+1 ≠ 0)).ge
  obtain ⟨L,lpos,inner⟩ := promise_boost lo.le hi
  obtain ⟨U,_,upper⟩ := unbounded_upper
  refine ⟨M*2*L+U*K,by positivity,?_⟩
  intro I B _ _ f g dense
  set a := udeg (ordinary I) f (1/2)
  set b := udeg (ordinary B) g δ
  set D := udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3)
  constructor
  · have lower : a * b ≤ 2 * D := by
      rcases Nat.eq_zero_or_pos b with hb|hb
      · simp [hb]
      have count : Fintype.card I ≤ K*M*2*(a/2+1) := by
        apply (dense.trans (Nat.mul_le_mul_left K (outer I f))).trans
        rw [← mul_assoc, mul_assoc (K*M)]
        exact Nat.mul_le_mul_left _ (by omega)
      have charge : (1+17*η)^Fintype.card I ≤ (2:ℝ)^(a/2+1) := by
        apply (pow_le_pow_right₀ (by linarith : 1 ≤ 1+17*η) count).trans
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) small _
      have h : a ≤ D / b + a / 2 := signed_truncation f g pos.le lo price charge hb
      have w : a ≤ 2 * (D / b) := by omega
      apply (Nat.mul_le_mul_right b w).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self D b)
    calc
      _ ≤ M * a * (L * b) := Nat.mul_le_mul (outer I f) (inner B g)
      _ = M * L * (a * b) := by ring
      _ ≤ M * L * (2 * D) := Nat.mul_le_mul_left _ lower
      _ = M * 2 * L * D := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · apply (upper I (fun _ => B) f (fun _ => g)).trans
    calc
      _ ≤ U * (K * udeg (ordinary I) f (1/3)) * udeg (ordinary B) g (1/3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left U ((bounded_card f).trans dense))
          (Finset.sup_le fun _ _ => le_rfl)
      _ = U * K * (udeg (ordinary I) f (1/3) * udeg (ordinary B) g (1/3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

#check linear_outer
#print axioms linear_outer
end
end PartialComposition.Unbounded
