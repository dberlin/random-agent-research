module

public import TensorLocal
import all RoundingProfile

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Finset WeightedRounding Real
open scoped Classical
variable {G : ℕ} {I : Fin G → Type} {d : ℝ}

def envelope (D : Fin G → ℕ) : ℝ := 1 + ∑ g, decay g.val * D g

lemma envelope_one (D : Fin G → ℕ) : 1 ≤ envelope D :=
  le_add_of_nonneg_right (sum_nonneg fun g _ => mul_nonneg (decay_pos g.val).le (Nat.cast_nonneg _))

def precisionFor (D : Fin G → ℕ) := RoundingProfile.depth (envelope D)

theorem reserve_cost (D : Fin G → ℕ) :
    (∑ g : Fin G, decay g.val * cap (D g) (precisionFor D) (reserve g)) ≤ 16777217 := by
  let E (i : ℕ) := if h : i < G then D ⟨i,h⟩ else 0
  have e : RoundingProfile.profile E G = envelope D := by
    rw [RoundingProfile.profile,← Fin.sum_univ_eq_sum_range]
    simp [E,envelope]
  have t := RoundingProfile.paid E G
  rw [e,← Fin.sum_univ_eq_sum_range] at t
  simpa [E,RoundingProfile.shift,reserve,precisionFor] using t

lemma base_cost (w : ∀ g, I g → ℝ) (hw : ∀ g i, d*(2:ℝ)⁻¹^(g.val+1) < w g i)
    (s : ∀ g, Finset (I g)) (hs : (∑ g, ∑ i ∈ s g, w g i) ≤ d) :
    (∑ g, ((s g).card:ℝ)*(d*decay g.val)) ≤ 2*d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro g _
  rw [← nsmul_eq_mul,← sum_const,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e := hw g i
  rw [pow_succ] at e
  rw [decay,one_div]
  linarith only [e]

lemma cost_bound (hd : 0 < d) (D : Fin G → ℕ) (n : Fin G → ℕ)
    (hbase : (∑ g, (n g:ℝ)*(d*decay g.val)) ≤ 2*d) :
    (∑ g, (localCharge (precisionFor D) (D g) (n g) g:ℝ)*(d*decay g.val)) ≤
    (cost RoundingProfile.offset (precisionFor D):ℝ)*(2+8*16777217)*d := by
  let h := precisionFor D
  let c : ℝ := cost RoundingProfile.offset h
  have eq (g : Fin G) : (localCharge h (D g) (n g) g:ℝ)*(d*decay g.val) =
      c*((n g:ℝ)*(d*decay g.val) + 8*d*(decay g.val * cap (D g) h (reserve g))) := by
    unfold localCharge c
    push_cast
    ring
  change (∑ g, (localCharge h (D g) (n g) g:ℝ)*(d*decay g.val)) ≤ _
  simp_rw [eq]
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hbase
    (mul_le_mul_of_nonneg_left (reserve_cost D) (by positivity : (0:ℝ) ≤ 8*d)))
    (show 0 ≤ c by unfold c; positivity)) ?_
  exact le_of_eq (by unfold c h; ring)

def constantFactor : ℝ := 29*(scale RoundingProfile.offset:ℝ)*4*(2+8*16777217)

lemma total_charge (hd : 0 < d) (D : Fin G → ℕ) :
    (cost RoundingProfile.offset (precisionFor D):ℝ)*(2+8*16777217)*d ≤
      constantFactor * log (2*envelope D) * d := by
  have a : (cost RoundingProfile.offset (precisionFor D):ℝ) ≤
      29*(scale RoundingProfile.offset:ℝ)*((precisionFor D:ℝ)+1) := by
    exact_mod_cast cost_linear RoundingProfile.offset (precisionFor D)
  have h := a.trans (mul_le_mul_of_nonneg_left (RoundingProfile.depth_log (envelope_one D))
    (by positivity))
  apply mul_le_mul_of_nonneg_right _ hd.le
  unfold constantFactor
  linarith only [h]

end PartialComposition.TensorUpper
