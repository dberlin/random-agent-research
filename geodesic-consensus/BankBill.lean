module

public import BankLaunch

@[expose] public section
namespace GeodesicConsensus.Reference.Bank
open Finset Equiv Switch Real
open scoped Classical
noncomputable section

variable {I B K : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K] {P k b r s : ℕ} {S : Word I}
  (L : Bank I B K P) (F : Word K → Bool) (C : Cuts k b P) (O : ActiveOrder S k)

omit [Fintype K] in
private lemma path (σ : Perm K) (x : Word K) (p : List K) :
    changes (pull F σ) x p = changes F (x ∘ σ) (p.map σ.symm) := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih => rw [List.map_cons,changes,changes,relabel,ih]; rfl

lemma score (σ : Perm K) (x : Word K) : W (pull F σ) x ≤ W F (x ∘ σ) := by
  apply Finset.sup_le
  intro p hp
  rw [path]
  exact prefix_le _ _ ((mem_orders.mp hp).1.map σ.symm.injective)

def cost (y : Word K) := layoutMean S (L.word 0)
  (fun σ z => (L.schedule (pull F σ) C O).internalCost z) y

omit [Fintype K] [DecidableEq K] in
private lemma nn (σ : Perm K) (z : Word I) : 0 ≤ (L.schedule (pull F σ) C O).internalCost z :=
  sum_nonneg fun _ _ => Leg.nonneg _ _

lemma cost_nn (y : Word K) : 0 ≤ L.cost F C O y := by
  refine div_nonneg (sum_nonneg fun z _ => sum_nonneg fun σ _ =>
    mul_nonneg ?_ (L.nn F C O σ z)) (Nat.cast_nonneg _)
  unfold given; split <;> positivity

theorem cost_moment (bal : ∀ t, ones (L.u t) = L.a) (population : ones S + P*L.a = r+L.j)
    {p : ℝ} (hp : 1 ≤ p) :
    (layerMean (r+L.j) (fun y => L.cost F C O y ^ p)) ^ (1/p) ≤
      (2*√L.H + 2*√p) * ActiveOrder.potential S k := by
  refine layout_moment S (L.word 0) _ ?_ (L.nn F C O) hp ?_ (fun σ => L.moment (pull F σ) C O hp)
  · intro z hz
    rw [L.weight bal,mem_layer.mp hz,population]
  · unfold ActiveOrder.potential splitSum splitCost
    positivity

/-- At fixed active word the optimal physical score is common to every
compatible layout. Only the two packet charges still need averaging. -/
private lemma fixed (z : Word I) (hz : ones z = ones S) (y : Word K)
    (hy : ones y = ones (L.word 0 z)) :
    ((2*k : ℕ) : ℝ) ≤ W F y + conditional (L.word 0 z)
      (fun σ => (L.schedule (pull F σ) C O).launches z) y +
      2*b*conditional (L.word 0 z) (fun σ => (L.schedule (pull F σ) C O).internalCost z) y := by
  obtain ⟨τ,hτ⟩ := permuted_word hy.symm
  let T := L.word 0 z
  have mass : ∑ σ, given T y σ = 1 := by rw [← hτ]; exact given_mass T τ
  have step (σ : Perm K) : given T y σ * ((2*k : ℕ) : ℝ) ≤
      given T y σ * (W F y + (L.schedule (pull F σ) C O).launches z +
        2*b*(L.schedule (pull F σ) C O).internalCost z) := by
    unfold given; split
    · next eq =>
        have sc := score F σ T
        rw [eq] at sc
        exact mul_le_mul_of_nonneg_left ((L.bill (pull F σ) C O z hz).trans
          (add_le_add (add_le_add (Nat.cast_le.mpr sc) le_rfl) le_rfl)) (by positivity)
    · simp
  have h := sum_le_sum (s := univ) fun σ _ => step σ
  simp only [mul_add,sum_add_distrib,← sum_mul,mass,one_mul] at h
  simp_rw [mul_left_comm (given T y _) (2*(b:ℝ))] at h
  rw [← mul_sum] at h
  exact h

/-- The deficit on an arbitrary physical start in the requested layer. -/
theorem pointwise (band : Band F r s) (height : L.H = s+2) (fit : L.a ≤ r)
    (offset : L.j ≤ s) (bal : ∀ t, ones (L.u t) = L.a) (population : ones S + P*L.a = r+L.j)
    (dim : 2*k ≤ Fintype.card K) (y : Word K) (hy : ones y = r+L.j) :
    (deficit F y : ℝ) ≤ (Fintype.card K : ℝ) - (2*k : ℕ) +
      (2*k : ℕ) * (64*((s:ℝ)+2)^2 / (L.a+1)) + 2*b*L.cost F C O y := by
  let c : ℝ := ((2*k : ℕ) : ℝ) - W F y - (2*k : ℕ) * (64*((s:ℝ)+2)^2 / (L.a+1))
  have bound : c ≤ 2*b*L.cost F C O y := by
    have pos : 0 < ((layer I (ones S)).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨S,mem_layer.mpr rfl⟩)
    unfold cost layoutMean layerMean
    rw [← mul_div_assoc,le_div_iff₀ pos,mul_sum,mul_comm c,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    have wt := mem_layer.mp hz
    have h := L.fixed F C O z wt y (by rw [L.weight bal,wt,population,hy])
    have a := L.launches F C O band height fit offset bal population z wt y hy
    unfold c; linarith only [h,a]
  unfold deficit
  by_cases h : W F y ≤ Fintype.card K
  · rw [Nat.cast_sub h]; unfold c at bound; linarith only [bound]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    have dim : ((2*k : ℕ) : ℝ) ≤ Fintype.card K := Nat.cast_le.mpr dim
    exact add_nonneg (add_nonneg (sub_nonneg.mpr dim) (by positivity))
      (mul_nonneg (by positivity) (L.cost_nn F C O y))

end
end GeodesicConsensus.Reference.Bank
