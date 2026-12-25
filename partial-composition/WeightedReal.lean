module
public import WeightedSimultaneous
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

/-- Weighted degree on real space, with repetitions charged at every product. -/
inductive Cost {I : Type} (μ : I → ℝ) : ℝ → ((I → ℝ) → ℝ) → Prop where
  | const (c : ℝ) : Cost μ 0 (fun _ => c)
  | var (i : I) : Cost μ (μ i) (fun z => z i)
  | add {a p q} : Cost μ a p → Cost μ a q → Cost μ a (fun z => p z + q z)
  | mul {a b p q} : Cost μ a p → Cost μ b q → Cost μ (a+b) (fun z => p z * q z)
  | mono {a b p} : Cost μ a p → a ≤ b → Cost μ b p

variable {I : Type} {μ : I → ℝ} {w : I → ℕ} {L B : ℝ}

theorem Budget.cost {D : ℕ} {p : (I → ℝ) → ℝ} (h : Budget w (fun i z => z i) D p)
    (hL : 0 < L) (price : ∀ i, L * μ i ≤ w i) : Cost μ (D / L) p := by
  induction h with
  | const a => simpa only [Nat.cast_zero, zero_div] using Cost.const (μ:=μ) a
  | var i => exact (Cost.var i).mono ((le_div_iff₀ hL).mpr ((mul_comm _ _).trans_le (price i)))
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => rw [Nat.cast_add,add_div]; exact ih.mul jh
  | mono _ hab ih => exact ih.mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hL.le)

/-- The degree comparison used for substitution into a Boolean cube. The
real budget is not rounded separately at each multiplication. -/
theorem Cost.subst {Ω J : Type} {x : J → Ω → ℝ} {p : (I → ℝ) → ℝ}
    (h : Cost μ B p) (t : Ω → I → ℝ) (hL : 0 ≤ L)
    (ht : ∀ i, ∃ k : ℕ, (k : ℝ) ≤ L * μ i ∧ Deg x k (fun z => t z i)) :
    ∃ k : ℕ, (k : ℝ) ≤ L * B ∧ Deg x k (fun z => p (t z)) := by
  induction h with
  | const a => exact ⟨0,by simp,Deg.const a⟩
  | var i => exact ht i
  | add _ _ ih jh =>
    obtain ⟨a,ha,hp⟩ := ih
    obtain ⟨b,hb,hq⟩ := jh
    exact ⟨max a b,by rw [Nat.cast_max]; exact max_le ha hb,
      (hp.mono (le_max_left _ _)).add (hq.mono (le_max_right _ _))⟩
  | mul _ _ ih jh =>
    obtain ⟨a,ha,hp⟩ := ih
    obtain ⟨b,hb,hq⟩ := jh
    exact ⟨a+b,by rw [Nat.cast_add,mul_add]; exact add_le_add ha hb,hp.mul hq⟩
  | mono _ hab ih =>
    obtain ⟨a,ha,hp⟩ := ih
    exact ⟨a,ha.trans (mul_le_mul_of_nonneg_left hab hL),hp⟩

theorem HasWitness.reweight {n : ℕ} {v u : Fin n → ℝ} {A C : Set (Cube (Fin n))}
    (h : HasWitness v A C B) (nn : 0 ≤ L) (price : ∀ i, u i ≤ L * v i) :
    HasWitness u A C (L*B) := by
  obtain ⟨H,U,V,hu,hv,eq⟩ := h
  have e (a : Fin n → H.E) (ha : ∑ i, v i * ‖a i‖^2 ≤ B) : ∑ i, u i * ‖a i‖^2 ≤ L*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha nn)
    rw [mul_sum]
    apply sum_le_sum; intro i _
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (price i) (sq_nonneg _)
  exact ⟨H,U,V,fun x hx => e _ (hu x hx),fun y hy => e _ (hv y hy),eq⟩

/-- A common scale avoids any additive loss at low cost, even for zero inputs. -/
theorem integer_prices [Fintype I] (pos : ∀ i, 0 < μ i) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, 1 ≤ L * μ i := by
  let L := 1 + ∑ i, (μ i)⁻¹
  have nn (i) : 0 ≤ (μ i)⁻¹ := (inv_pos.mpr (pos i)).le
  have sum := sum_nonneg (s:=univ) (fun i _ => nn i)
  refine ⟨L,by unfold L; positivity,fun i => ?_⟩
  rw [← div_le_iff₀ (pos i), one_div]
  exact (single_le_sum (fun j _ => nn j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

#check Budget.cost
#print axioms Budget.cost
#check Cost.subst
#print axioms Cost.subst
#check HasWitness.reweight
#print axioms HasWitness.reweight
#check integer_prices
#print axioms integer_prices
end PartialComposition.Weighted
