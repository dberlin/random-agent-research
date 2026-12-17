import SharedSummaries.Cell
import SharedSummaries.AdaptiveMoment

open SharedSummaries Finset Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {b : ℕ}

abbrev Mask (b : ℕ) := Fin b → Option Bit
abbrev Input (b : ℕ) := Word (2*b)

def entry : Option Bit → ℝ
  | none => 0
  | some a => SharedSummaries.sign a

def active (z : Mask b) := univ.filter fun i => z i ≠ none
def size (z : Mask b) : ℝ := (active z).card
def score (z : Mask b) (p : Word b) := ∑ i, entry (z i) * SharedSummaries.sign (p i)
def Hit (R : ℝ) (z : Mask b) (p : Word b) :=
  0 < size z ∧ 2 * √(R * size z) ≤ score z p

def Unread (S : Finset (Fin b)) {α : Type} (z : Input b → α) :=
  ∀ x y, (∀ i, i ∉ S.image evenPos → x i = y i) → z x = z y

theorem abs_entry (s : Option Bit) : |entry s| ≤ 1 := by
  cases s <;> simp [entry,abs_sign]

theorem score_le (z : Mask b) (p : Word b) : score z p ≤ size z := by
  unfold score size active
  rw [← sum_boole]
  refine sum_le_sum fun i _ => ?_
  cases h : z i
  · simp [entry]
  · rename_i a
    simpa [entry, abs_mul, abs_sign] using le_abs_self (SharedSummaries.sign a * SharedSummaries.sign (p i))

private def normalized (z : Mask b) (i : Fin b) := entry (z i) / √(size z)
private def trial (z : Mask b) (p : Word b) := ∑ i, normalized z i * SharedSummaries.sign (p i)

private theorem trial_eq (z : Mask b) (p : Word b) : trial z p = score z p / √(size z) := by
  simp only [trial, normalized, score, div_mul_eq_mul_div, sum_div]

private theorem norm_le (z : Mask b) (i : Fin b) : |normalized z i| ≤ 1 := by
  by_cases h : z i = none
  · simp [normalized,h,entry]
  have h1 : (1:ℝ) ≤ size z := by
    unfold size
    exact_mod_cast (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩ : 0 < (active z).card)
  have h2 : 1 ≤ √(size z) := Real.one_le_sqrt.mpr h1
  rw [normalized, abs_div, abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (by linarith : 0 < √(size z)),one_mul]
  exact (abs_entry _).trans h2

private theorem mask_moment (z : Mask b) (h : ℕ) (hh : 0 < h) :
    ∑ x : Word b, trial z x ^ (2*h) ≤ (2:ℝ)^b * (2*(h:ℝ))^h := by
  let t := (active z).card
  let e := (active z).equivFin.symm
  let a := fun i : Fin t => (e i).val
  let flip (i : Fin t) : Equiv.Perm (Word b) := Equiv.addRight (Pi.single (a i) 1)
  let s := fun (x : Word b) (i : Fin t) => entry (z (a i)) * SharedSummaries.sign (x (a i))
  have hs (x : Word b) (i : Fin t) : |s x i| ≤ 1 := by
    rw [show s x i = _ by rfl, abs_mul,abs_sign,mul_one]; exact abs_entry _
  have hf (x : Word b) (i j : Fin t) : s (flip i x) j = if j = i then -s x j else s x j := by
    change entry (z (a j)) * SharedSummaries.sign (x (a j) + (Pi.single (a i) 1 : Word b) (a j)) = _
    by_cases hji : j = i
    · simp [hji,s,sign_add,show SharedSummaries.sign 1 = -1 by simp [SharedSummaries.sign]]
    have ne : a j ≠ a i := fun he => hji (e.injective (Subtype.ext he))
    simp [s, hji, Pi.single_eq_of_ne ne]
  have hsum (x : Word b) : (∑ i, s x i) = score z x := by
    unfold score
    rw [← sum_subset (subset_univ (active z)) (by
      intro i _ hi
      have : z i = none := by simpa [active] using hi
      simp [this,entry]), ← sum_attach (active z)]
    exact Equiv.sum_comp e (fun i => entry (z i.val) * SharedSummaries.sign (x i.val))
  have hm := Moment.flip_moment s flip hs hf h
  simp only [hsum,card_word,Nat.cast_pow,Nat.cast_ofNat] at hm
  simp only [trial_eq,div_pow,← sum_div]
  by_cases ht : t = 0
  · simp [size, show (active z).card = 0 from ht, zero_pow (by omega : 2*h ≠ 0)]
  have hp : 0 < size z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  rw [div_le_iff₀ (by positivity),pow_mul (√(size z)),sq_sqrt hp.le,mul_assoc,← mul_pow]
  exact hm

open SharedSummaries.AdaptiveSummary

def cellCost (b s h : ℕ) (R : ℝ) := 72*(b:ℝ)^2 *
  ((2*(2*(h:ℝ))^h + (b:ℝ)^(2*h)*(64*b*γ^s)) / R^h)

/-- Arbitrary input-dependent ternary masks constant only on the specified cells.
    The support can be different on every cell. -/
theorem masked_cell (hb : 21 ≤ b) (S : Finset (Fin b)) (z : Input b → Mask b)
    (hz : Unread S z) (h : ℕ) (hh : 0 < h) {R : ℝ} (hr : 0 < R) :
    success b (fun x p => 0 < size (z x) ∧ √(R * size (z x)) ≤ score (z x) p) ≤
      cellCost b S.card h R := by
  let F := fun x p => trial (z x) p ^ (2*h)
  have nn (x p) : 0 ≤ F x p := by unfold F; rw [pow_mul]; positivity
  have ref (x : Input b) : (∑ p ∈ primes b, F x (bits b p)/(p:ℝ)) ≤ 2*(2*(h:ℝ))^h := by
    refine (majorize hb _ (nn x)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^b)]
    exact mask_moment _ h hh
  have mean : referenceMean b F ≤ 2*(2*(h:ℝ))^h := by
    unfold referenceMean
    rw [div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun x _ => ref x).trans_eq ?_
    simp [Input,mul_comm]
  let U := Fin (2*h) → Fin b
  let f := fun (u : U) x => ∏ j, normalized (z x) (u j)
  let g := fun (u : U) p => ∏ j, SharedSummaries.sign (bits b p (u j))
  have expand : countMean b F - referenceMean b F = ∑ u : U, discrepancy b (f u) (g u) := by
    unfold countMean referenceMean discrepancy
    rw [← sub_div, ← sum_sub_distrib]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm (s := (univ : Finset U))]
    congr 1
    apply sum_congr rfl
    intro x _
    simp only [mul_sum]
    rw [← sum_sub_distrib,sum_comm (s := (univ : Finset U))]
    apply sum_congr rfl
    intro p _
    have eq : F x (bits b p) = ∑ u : U, f u x * g u p := by
      unfold F trial
      rw [Fintype.sum_pow]
      exact sum_congr rfl fun u _ => prod_mul_distrib
    simp only [← mul_assoc,← sum_mul,← eq]
    split <;> ring
  have bd (u : U) : discrepancy b (f u) (g u) ≤ 64*b*γ^S.card := by
    apply (le_abs_self _).trans (cell_discrepancy_le hb S _ _ ?_ ?_ ?_)
    · intro x
      unfold f; rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => norm_le _ _)
    · intro p _; simp [g,abs_prod,abs_sign]
    · intro x y he; unfold f; rw [hz x y he]
  have e := sum_le_sum (s := univ) fun u _ => bd u
  rw [← expand] at e
  simp only [sum_const,card_univ,U,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at e
  apply (success_le hb _ (fun x p => F x p / R^h) (fun x p => div_nonneg (nn x p) (by positivity)) ?_).trans
  · unfold cellCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have fac (P : Prop) [Decidable P] (a : ℝ) : (if P then a / R^h else 0) = (if P then a else 0)/R^h := by split <;> simp
    simp only [fac,← sum_div]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((sub_le_iff_le_add'.mp e).trans (add_le_add_left mean _)) (by positivity)
  · intro x p he
    obtain ⟨ht,hs⟩ := he
    rw [one_le_div (by positivity)]
    unfold F; rw [trial_eq,pow_mul]
    apply pow_le_pow_left₀ hr.le _
    rw [← sq_sqrt hr.le]
    apply pow_le_pow_left₀ (sqrt_nonneg _) _
    rw [le_div_iff₀ (sqrt_pos.2 ht), ← Real.sqrt_mul hr.le]
    exact hs

#print axioms masked_cell
end AlignedCells
