module

public import Incidence
public import SharpSplit

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv Real
open scoped Real Classical
noncomputable section

/-- The two sides of the split enter symmetrically. -/
def linearPrice (q k l : ℕ) (c : ℝ) : ℝ :=
  √((q:ℝ)/π) * (√((k:ℝ)*l))⁻¹ * (c/2) + 2*(1/(k:ℝ) + 1/(l:ℝ))

private lemma tangent {i j k l q : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 < k) (hl : 0 < l) (hq : 0 < q) (e : i+j = q) :
    2 * √(i*j*k*l / (2*π*q)) / (k*l) ≤ √(q/π) * (√(k*l))⁻¹ * ((1+i/q)/2) := by
  have h : 8*(i*j) ≤ (q+i)^2 := by rw [← e]; nlinarith [sq_nonneg (2*i-j)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow (√(q/π)),inv_pow,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  nlinarith only [h]

variable {I : Type} [Fintype I] [DecidableEq I] {S : Word I}

private lemma per_vertex (f : Word I → Bool) (b : Bool) (y : Word I)
    (R : Finset (Sites y b)) (labels : R = univ.filter fun a => neighbour f b y a.val = true)
    {q k : ℕ} (sz : Fintype.card (Sites y b) = q) (kp : 0 < k) (lt : k < q) :
    2 * √((R.card:ℝ)*(q-R.card:ℕ)*k*(q-k:ℕ)/(2*π*q)) / ((k:ℝ)*(q-k:ℕ)) ≤
      √((q:ℝ)/π) * (√((k:ℝ)*(q-k:ℕ)))⁻¹ * (credit f b y/2) := by
  have qp : 0 < q := kp.trans lt
  have lp : 0 < q-k := Nat.sub_pos_of_lt lt
  by_cases h : f y = b
  · let n := (univ.filter fun a : Sites y b => f (flip y a.val) = b).card
    have c : credit f b y = 1 + (n:ℝ)/q := by
      simp only [credit,tone,h,ite_true,sz,← sum_filter,sum_const,nsmul_eq_mul,mul_one,n]
    have e : R.card + (q-R.card) = q := Nat.add_sub_of_le ((card_le_univ _).trans_eq sz)
    rw [c]
    have red : R.card = (univ.filter fun a : Sites y b => f (flip y a.val) = true).card := by
      simp only [labels,neighbour,h,ite_true]
    cases b
    · have pair := card_filter_add_card_filter_not (s := univ)
        (fun a : Sites y false => f (flip y a.val) = true)
      simp only [Bool.not_eq_true,card_univ,sz,← red] at pair
      have eq : n = q-R.card := by change R.card + n = q at pair; omega
      rw [eq,mul_comm (R.card:ℝ)]
      exact tangent (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by exact_mod_cast (Nat.add_comm _ _).trans e)
    · have eq : n = R.card := red.symm
      rw [eq]
      exact tangent (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by exact_mod_cast e)
  · have z : R = ∅ := by simp [labels,neighbour,h]
    have nn : 0 ≤ credit f b y := by
      unfold credit tone
      exact add_nonneg (by split <;> norm_num) (div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity))
    simp only [z,card_empty,Nat.cast_zero,zero_mul,zero_div,Real.sqrt_zero,mul_zero]
    positivity

/-- The vertex labels and the eligibility test both come from the physical table. -/
theorem linear_turn (f : Word I → Bool) (t : Turn S)
    (labels : ∀ y, t.red y = univ.filter fun a => neighbour f t.b y a.val = true) :
    layerMean (ones S) t.charge ≤ linearPrice t.q t.k (t.q-t.k)
      (layerMean (ones t.Y) (credit f t.b)) := by
  rw [mean_price]
  have h (y : Word I) (hy : y ∈ layer I (ones t.Y)) : t.atom y ≤
      linearPrice t.q t.k (t.q-t.k) (credit f t.b y) := by
    obtain ⟨σ,eq⟩ := permuted_word (mem_layer.mp hy).symm
    have sz := t.size (σ := σ) (y := y) (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have kp : 0 < t.k := t.left
    have lt : t.k < t.q := t.right
    have bound := Split.sharp_mean (t.red y) t.k kp (by rw [sz]; exact lt)
    rw [Split.mean_variation _ _ (by rw [sz]; exact kp.trans lt)] at bound
    simp only [sz] at bound
    exact bound.trans (add_le_add (per_vertex f t.b y _ (labels y) sz kp lt) le_rfl)
  have pos : (0:ℝ) < (layer I (ones t.Y)).card := by
    exact_mod_cast card_pos.mpr (show (layer I (ones t.Y)).Nonempty from ⟨t.Y,mem_layer.mpr rfl⟩)
  refine (div_le_div_of_nonneg_right (sum_le_sum h) pos.le).trans_eq ?_
  unfold linearPrice layerMean
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_const,nsmul_eq_mul,add_div,
    mul_comm ((layer I (ones t.Y)).card:ℝ),mul_div_cancel_right₀ _ pos.ne']
  ring

end
end GeodesicConsensus.Reference
