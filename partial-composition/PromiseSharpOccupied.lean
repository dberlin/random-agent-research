module

public import PromiseSharpRestriction

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset ParityReset
open scoped Classical
variable {G M : ℕ}

def occupied (G M : ℕ) := univ.image (bin (G:=G) (M:=M))

def useful (G M : ℕ) := (occupied G M).filter fun b => b+6 < G

def jumps (G M s : ℕ) := if h : s+6 < G then M * need counts (⟨s+6,h⟩ : Fin G) else 0

lemma low_bin (a : AllSigns G M) : bin a ≤ level a.2.1 :=
  (Nat.log_mono_right (gate_bounds a.2).2).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

lemma few (h : 0 < G) (M : ℕ) : (occupied G M).card ≤ G := by
  suffices sub : occupied G M ⊆ range G by simpa using card_le_card sub
  intro j hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hj
  apply mem_range.mpr
  apply (low_bin a).trans_lt
  cases a.2.1 with
  | none => exact Nat.sub_lt h (by decide)
  | some i => exact i.isLt

/-- Each occupied bin absorbs at most seven tags. Drop the last six
nominal levels first so the shifted thresholds remain meaningful. -/
lemma many_useful (h : 12 ≤ G) (p : 0 < M) : G ≤ 14*(useful G M).card := by
  let wire : Fin (G-6) → AllSigns G M := fun i =>
    (⟨0,p⟩,some ⟨i.val,by omega⟩,⟨0,by positivity⟩)
  have low (i : Fin (G-6)) : bin (wire i) ≤ i.val := low_bin (wire i)
  have high (i : Fin (G-6)) : i.val ≤ bin (wire i)+6 := bin_high (wire i)
  have member (i) : bin (wire i) ∈ useful G M := mem_filter.mpr
    ⟨mem_image.mpr ⟨wire i,mem_univ _,rfl⟩,by have := low i; omega⟩
  let tag : Fin (G-6) → Fin 7 × ↥(useful G M) := fun i =>
    (⟨i.val-bin (wire i),by have := high i; omega⟩,⟨_,member i⟩)
  have inj : Function.Injective tag := by
    intro i j e
    have a : i.val-bin (wire i) = j.val-bin (wire j) := congrArg (fun x => x.1.val) e
    have b : bin (wire i) = bin (wire j) := congrArg (fun x => x.2.val) e
    apply Fin.ext
    have := low i
    have := low j
    omega
  have a : G-6 ≤ 7*(useful G M).card := by simpa using Fintype.card_le_of_injective tag inj
  omega

lemma actual_jumps (E : Concrete G) (M s : ℕ) : Suffix.Requires (Suffix.repeated M E.law)
    (univ.filter fun a : AllSigns G M => s ≤ bin a) (jumps G M s) := by
  by_cases h : s+6 < G
  · simpa only [jumps,dite_eq_left h,Nat.add_sub_cancel] using actual_order E M ⟨s+6,h⟩
  intro S _
  simp [jumps,h]

lemma per_bin (s : ℕ) (h : s+6 < G) :
    (M:ℝ)*scale G ≤ 2048000*Real.sqrt G*(2^s*(jumps G M s:ℝ)) := by
  have a := charge_floor (⟨s+6,h⟩ : Fin G)
  change scale G ≤ 32000*Real.sqrt G*(2^(s+6)*(need counts (⟨s+6,h⟩ : Fin G):ℝ)) at a
  rw [jumps,dite_eq_left h,Nat.cast_mul]
  rw [pow_add] at a
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg M)).trans_eq (by ring)

def cumulative (G M : ℕ) := ∑ s ∈ occupied G M, 2^s*jumps G M s

lemma cumulative_min (h : 12 ≤ G) (p : 0 < M) :
    (M:ℝ)*scale G*Real.sqrt G ≤ 28672000*(cumulative G M:ℝ) := by
  have g : 0 < G := by omega
  have count : (G:ℝ) ≤ 14*((useful G M).card:ℝ) := by exact_mod_cast many_useful h p
  have each (s) (hs : s ∈ useful G M) := per_bin (M:=M) s (mem_filter.mp hs).2
  have a := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,← mul_sum] at a
  have cap : ∑ s ∈ useful G M, (2:ℝ)^s*(jumps G M s:ℝ) ≤ (cumulative G M:ℝ) := by
    unfold cumulative
    push_cast
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have b := a.trans (mul_le_mul_of_nonneg_left cap (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt G by positivity)
  rw [mul_comm (Real.sqrt G) (_ * Real.sqrt G),mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have pos := scale_pos G
  linarith only [b,mul_le_mul_of_nonneg_left count (show 0 ≤ (M:ℝ)*scale G by positivity)]

/-- Sharpness with the *same law* in the exact occupied-bin convention of
the cumulative upper theorem. -/
theorem sharp_occupied (h : 12 ≤ G) (E : Concrete G) :
    let M := copies G (100*G)
    M ≤ finalD E M ∧ Fintype.card (AllSigns G M) ≤ (finalD E M)^2 ∧
    G ≤ 14*(occupied G M).card ∧ (occupied G M).card ≤ G ∧
    Suffix.Test (E.finalOuter M) (Suffix.repeated M E.law) ∧
    (∀ s ∈ occupied G M, Suffix.Requires (Suffix.repeated M E.law)
      (univ.filter fun a : AllSigns G M => s ≤ bin a) (jumps G M s)) ∧
    (finalD E M:ℝ)*Real.sqrt G ≤ 4587520000*(factor:ℝ)*(cumulative G M:ℝ) := by
  let M := copies G (100*G)
  have pos : 0 < M := pow_pos n_pos _
  have g : 0 < G := by omega
  have count : G ≤ 14*(occupied G M).card := (many_useful h pos).trans
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))
  refine ⟨degree_min E g M,outer_polynomial E g,count,few g M,(E.all_total M).1.test,
    fun s _ => actual_jumps E M s,?_⟩
  obtain ⟨P⟩ := filter_exists g
  have up : (finalD E M:ℝ) ≤ (factor:ℝ)*M*(160*scale G) := by
    unfold scale
    exact_mod_cast upper E g P
  apply (mul_le_mul_of_nonneg_right up (Real.sqrt_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left (cumulative_min h pos) (Nat.cast_nonneg (α:=ℝ) factor)]

end PartialComposition.Sharp
