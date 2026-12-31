module

public import TensorLocal
import all WeightedRounding

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Finset WeightedRounding
open scoped Classical
variable {G : ℕ} {I : Fin G → Type}

lemma combined_error (G : ℕ) : inflation reserve (univ : Finset (Fin G)) - 1 ≤ 1/32 := by
  apply le_trans _ (schedule_error G)
  unfold inflation
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + decay (schedule i)/64)]
  refine sub_le_sub ?_ le_rfl
  apply prod_le_prod₀
  · intro i _
    have := decay_pos (reserve i)
    positivity
  · intro i _
    have e : decay (reserve i) = decay (schedule i.val)/2 := by
      change ((1:ℝ)/2)^(schedule i.val+1) = _
      rw [pow_succ,decay]
      ring
    rw [e]
    linarith [decay_pos (schedule i.val)]

lemma plateau_sign {t : ℝ} (ht : IsPlateau t) (j : ℕ) : plateau j t = realSign t := by
  rw [realSign]
  split
  next h => exact plateau_one ht.2 (by simpa only [abs_of_nonneg h] using ht.1) _
  next h =>
    have p := plateau_one (t := -t) (by simpa only [abs_neg] using ht.2)
      (by simpa only [abs_of_neg (not_le.mp h)] using ht.1) j
    rw [plateau_odd] at p
    exact neg_eq_iff_eq_neg.mp p

abbrev Choice (I : Fin G → Type) := ∀ g, Finset (I g)

def slots (s : Choice I) (g) := (s g).map (slot g)

lemma source (s : Finset (Choice I)) (c : Choice I → ℝ) (x : Fin G → (Σ g, I g) → ℝ)
    (off : ∀ u, u ∉ s → c u = 0) [∀ g, Fintype (I g)] :
    tensor univ s c (term slots (fun _ => id) x) = evalMulti c (fun g i => x g ⟨g,i⟩) := by
  unfold evalMulti tensor
  rw [← sum_subset (subset_univ s) (f := fun u => c u * ∏ g, ∏ i ∈ u g, x g ⟨g,i⟩)
    (fun u _ hu => by rw [off u hu,zero_mul])]
  apply sum_congr rfl
  intro u _
  rw [mul_comm]
  apply congrArg (c u * ·)
  apply prod_congr rfl
  intro i _
  rw [term,slots,prod_map]
  rfl

variable [∀ g, Fintype (I g)]

theorem accuracy (h : ℕ) (D : Fin G → ℕ)
    (A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ)
    (correct : ∀ g s (z : Box I), MvPolynomial.eval (z.val g) (A g s) = effect h (D g) g s z)
    (c : Choice I → ℝ)
    (unit : ∀ x : ∀ g, I g → ℝ, (∀ g i, |x g i| ≤ 1) → |evalMulti c x| ≤ 1)
    (bound : ∀ s, c s ≠ 0 → ∀ g, (s g).card ≤ D g)
    (x : ∀ g, I g → ℝ) (hx : ∀ g i, IsPlateau (x g i)) :
    |MvPolynomial.eval (Sigma.uncurry x) (tensorApply A c) -
      evalMulti c (fun g i => realSign (x g i))| ≤ 1/32 := by
  let z : Box I := ⟨x,fun g i => (hx g i).2⟩
  let s := univ.filter fun u => c u ≠ 0
  have off (u) (hu : u ∉ s) : c u = 0 := by simpa [s] using hu
  have price (u) (hu : u ∈ s) (g) (_ : g ∈ univ) : (slots u g).card ≤ D g := by
    rw [slots,card_map]
    exact bound u (mem_filter.mp hu).2 g
  have good (y : Fin G → (Σ g, I g) → ℝ) (hy : ∀ g i, |y g i| ≤ 1) :
      |tensor univ s c (term slots (fun _ => id) y)| ≤ 1 := by
    rw [source s c y off]
    exact unit _ fun g _ => hy g _
  have error := tensor_error (B := RoundingProfile.offset) univ s c slots (fun _ => id)
    field h reserve D field_bound price good (Classical.choose_spec Round.sequence) z
  rw [source s c _ off] at error
  have sign (g) (i : I g) : plateau (bits h) (field g ⟨g,i⟩ z) = realSign (x g i) := by
    rw [field_local]; exact plateau_sign (hx g i) _
  simp_rw [sign] at error
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (error.trans (combined_error G))
  congr 2
  unfold tensorApply tensor
  rw [map_sum,← sum_subset (subset_univ s) (fun u _ hu => by rw [off u hu,map_zero,zero_mul,map_zero])]
  apply sum_congr rfl
  intro u _
  rw [map_mul,map_prod,MvPolynomial.eval_C,mul_comm]
  apply congrArg (· * c u)
  apply prod_congr rfl
  intro g _
  rw [MvPolynomial.eval_rename]
  exact correct g (u g) z

end PartialComposition.TensorUpper
