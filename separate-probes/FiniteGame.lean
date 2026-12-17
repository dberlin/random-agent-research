module

public import Mathlib.Topology.Sion
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite mixtures and a one-sided minimax bound for games allowing double losses. -/
namespace Separate
open Finset
noncomputable section
variable {V S : Type} [Fintype V] [Fintype S]

structure Law (V : Type) [Fintype V] where
  wt : V → ℝ
  pos : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1

namespace Law
variable (p : Law V)
def avg (f : V → ℝ) := ∑ i, p.wt i * f i

theorem const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem mono {f g : V → ℝ} (h : ∀ i, f i ≤ g i) : p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i)

theorem add (f g : V → ℝ) : p.avg (fun i => f i + g i) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem scale (a : ℝ) (f : V → ℝ) : p.avg (fun i => a * f i) = a * p.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem swap (q : Law S) (f : V → S → ℝ) :
    p.avg (fun i => q.avg (f i)) = q.avg (fun j => p.avg (fun i => f i j)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def mix (q : S → Law V) (a : Law S) : Law V where
  wt i := a.avg fun s => (q s).wt i
  pos i := sum_nonneg fun s _ => mul_nonneg (a.pos s) ((q s).pos i)
  total := by
    simp only [avg]; rw [sum_comm]; simp only [← mul_sum, Law.total, mul_one]

theorem mixed (q : S → Law V) (a : Law S) (f : V → ℝ) :
    (mix q a).avg f = a.avg fun s => (q s).avg f := by
  simp only [avg, mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end Law

private def simplex (S : Type) [Fintype S] : Set (S → ℝ) :=
  {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1}

private theorem point (i : S) : ∃ a ∈ simplex S, ∀ f : S → ℝ, ∑ j, a j * f j = f i := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ⟨fun j => ?_, by simp⟩, fun f => ?_⟩
  · dsimp; split <;> norm_num
  · simp [ite_mul]

private theorem compact (S : Type) [Fintype S] : IsCompact (simplex S) := by
  have cl : IsClosed (simplex S) := by
    have e : simplex S = (⋂ i : S, {a : S → ℝ | 0 ≤ a i}) ∩ {a | ∑ i, a i = 1} := by
      ext; simp [simplex]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  apply isCompact_Icc.of_isClosed_subset cl (s := Set.Icc (0 : S → ℝ) 1)
  intro a ha
  refine ⟨ha.1, fun i => ?_⟩
  exact (single_le_sum (f := a) (fun j _ => ha.1 j) (mem_univ i)).trans_eq ha.2

private theorem convex (S : Type) [Fintype S] : Convex ℝ (simplex S) := by
  intro a ha b hb x y hx hy h
  refine ⟨fun i => add_nonneg (mul_nonneg hx (ha.1 i)) (mul_nonneg hy (hb.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    ha.2, hb.2, mul_one, h]

/-- If a pair pays at most one point in total, some distribution holds every
pure challenger to at most half a point. No symmetry assumption on optimal play. -/
theorem minimax [Nonempty S] (u : S → S → ℝ) (pair : ∀ i j, u i j + u j i ≤ 1) :
    ∃ p : Law S, ∀ j, p.avg (u j) ≤ 1/2 := by
  let F (a b : S → ℝ) := ∑ i, a i * ∑ j, b j * u j i
  have ne : (simplex S).Nonempty := by
    obtain ⟨a, ha, _⟩ := point (Classical.arbitrary S)
    exact ⟨a, ha⟩
  have left (b : S → ℝ) : QuasiconvexOn ℝ (simplex S) (fun a => F a b) := by
    intro r a ha c hc x y hx hy h
    refine ⟨convex S ha.1 hc.1 hx hy h, ?_⟩
    have e : F (x • a + y • c) b = x * F a b + y * F c b := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, ← mul_sum]
    change F _ _ ≤ r
    rw [e]
    apply (add_le_add (mul_le_mul_of_nonneg_left ha.2 hx) (mul_le_mul_of_nonneg_left hc.2 hy)).trans
    rw [← add_mul, h, one_mul]
  have right (a : S → ℝ) : QuasiconcaveOn ℝ (simplex S) (F a) := by
    intro r b hb c hc x y hx hy h
    refine ⟨convex S hb.1 hc.1 hx hy h, ?_⟩
    have e : F a (x • b + y • c) = x * F a b + y * F a c := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, ← mul_sum, mul_add]
      rw [mul_sum, mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
        (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    rw [e]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hb.2 hx) (mul_le_mul_of_nonneg_left hc.2 hy))
    rw [← add_mul, h, one_mul]
  obtain ⟨a, ha, b, hb, saddle⟩ := Sion.exists_isSaddlePointOn (f := F) ne (convex S)
    (compact S) (fun b _ => (show Continuous (fun a => F a b) by unfold F; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun b _ => left b) (convex S) ne (compact S)
    (fun a _ => (show Continuous (F a) by unfold F; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun a _ => right a)
  let p : Law S := ⟨b, hb.1, hb.2⟩
  have self : F b b ≤ 1/2 := by
    have z := p.mono (f := fun i => p.avg fun j => u i j + u j i) (g := fun _ => 1)
      (fun i => (p.mono (pair i)).trans_eq (p.const 1))
    simp only [Law.add, Law.const] at z
    rw [p.swap p u] at z
    change p.avg (fun i => p.avg fun j => u j i) ≤ 1/2
    linarith
  refine ⟨⟨a, ha.1, ha.2⟩, fun j => ?_⟩
  obtain ⟨c, hc, h⟩ := point j
  have z := (saddle b hb c hc).trans self
  unfold F at z
  change ∑ i, a i * u j i ≤ 1/2
  simpa only [h] using z

#print axioms minimax
end
end Separate
