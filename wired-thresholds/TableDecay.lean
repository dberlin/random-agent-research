import Kernel
import Thin

/-! # Charged table products: eliminating the long tables -/
namespace WiredThresholds
open Finset Real
open scoped BigOperators
noncomputable section
variable {Y L : Type} [Fintype Y] [DecidableEq Y] [Fintype L] {N d : ℕ}

/-- Union of all port supports of a single table. -/
def supportOf (P : Fin N → Fin d → Y → ZMod 2) (j : Fin N) : Finset Y :=
  univ.filter fun i => ∃ p, P j p i ≠ 0

omit [DecidableEq Y] in
theorem supports_charged (P : Fin N → Fin d → Y → ZMod 2) :
    (∑ j, (supportOf P j).card) ≤ portRead P := by
  unfold portRead
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have eq : (supportOf P j).card = ∑ i, if ∃ p, P j p i ≠ 0 then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]; rfl
  rw [eq]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i h
    obtain ⟨p, hp⟩ := h
    refine le_trans ?_ (single_le_sum (fun p _ => Nat.zero_le _) (mem_univ p))
    simp [hp]
  · exact Nat.zero_le _

private def arguments (P : Fin N → Fin d → Y → ZMod 2) (j : Fin N) : Bits Y →+ Bits (Fin d) :=
  AddMonoidHom.mk' (fun x p => ∑ i, P j p i * x i) (by
    intro x y; funext p; simp [mul_add, sum_add_distrib])

omit [DecidableEq Y] in
private lemma arguments_eq (P : Fin N → Fin d → Y → ZMod 2) (j : Fin N)
    (x y : Bits Y) (he : ∀ i ∈ supportOf P j, x i = y i) :
    arguments P j x = arguments P j y := by
  funext p
  change (∑ i, P j p i * x i) = ∑ i, P j p i * y i
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : P j p i = 0
  · simp [hi]
  rw [he i (mem_filter.mpr ⟨mem_univ _, p, hi⟩)]

omit [Fintype Y] [DecidableEq Y] in
private lemma long_charge {m W t : ℝ} (hm : 0 < m) (hd : 0 < (d:ℝ))
    (ht : t = 1 + 4 * d * W / m) (D : Fin N → Finset Y) (hw : (∑ j, ((D j).card : ℝ)) ≤ W) :
    4 * Fintype.card ({j // t < ((D j).card : ℝ)} × Fin d) ≤ m := by
  classical
  let H := {j // t < ((D j).card : ℝ)}
  have hp : 0 ≤ W := le_trans (by positivity) hw
  have hsum : (Fintype.card H : ℝ) * t ≤ W := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => t < ((D j).card : ℝ))] at hw
    have he : (Fintype.card H : ℝ) * t ≤ ∑ j : H, ((D j).card : ℝ) := by
      simpa using (sum_le_sum (s := (univ : Finset H)) (f := fun _ => t)
        (g := fun j : H => ((D j).card : ℝ)) (fun j _ => j.property.le))
    exact he.trans ((le_add_of_nonneg_right (by positivity)).trans hw)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  change 4 * ((Fintype.card H : ℝ) * d) ≤ m
  have ht' : 0 < t := by rw [ht]; positivity
  apply le_of_mul_le_mul_right _ ht'
  calc
    _ = 4 * d * ((Fintype.card H : ℝ) * t) := by ring
    _ ≤ 4 * d * W := by gcongr
    _ ≤ m * t := by rw [ht, mul_add, mul_one, mul_div_cancel₀ _ hm.ne']; linarith

/-- Nonasymptotic decay with an explicit bin count and intersection cap. -/
theorem table_decay (P : Fin N → Fin d → Y → ZMod 2) (F : Fin N → Bits (Fin d) → ℂ)
    (hF : ∀ t v, F t v ^ 6 = 1) (hm : 0 < Fintype.card Y) (hd : 0 < d)
    (hL : 4 * Fintype.card L ≤ Fintype.card Y) (A : Bits Y →+ Bits L)
    (w : Bits L → ℂ) (hw : ∀ z, ‖w z‖ ≤ 1)
    {B r : ℕ} {t : ℝ} (hB : 0 < B) (ht : t = 1 + 4 * d * (portRead P : ℝ) / Fintype.card Y)
    (hsmall : (portRead P : ℝ) * (t / B) ^ r < 1) :
    ‖𝔼 y, w (A y) * (ZMod.stdAddChar (weight y) * productPhase P F y)‖ ≤
      exp (-(fifthGap * Fintype.card Y / (8 * B * 384 ^ r))) := by
  classical
  let D := supportOf P
  let long (j : Fin N) := t < ((D j).card : ℝ)
  let H := {j // long j}
  let J := {j // ¬long j}
  have hread : (∑ j, ((D j).card : ℝ)) ≤ portRead P := by exact_mod_cast supports_charged P
  have hcharge : 4 * Fintype.card (H × Fin d) ≤ Fintype.card Y := by
    exact_mod_cast long_charge (by exact_mod_cast hm : (0 : ℝ) < Fintype.card Y)
      (by exact_mod_cast hd : (0 : ℝ) < d) ht D hread
  let K : Bits Y →+ Bits (L ⊕ H × Fin d) := AddMonoidHom.mk'
    (fun y => Sum.elim (A y) (fun z => arguments P z.1 y z.2)) (by
      intro y z; funext i; cases i <;> simp)
  obtain ⟨φ, I, hi, hφ, hz⟩ := information_set K univ
  rw [card_univ, Fintype.card_sum] at hi
  have hmass : Fintype.card Y ≤ 2 * I.card := by omega
  have hlight : (∑ j : J, ((D j).card : ℝ)) ≤ portRead P := by
    rw [← Fintype.sum_subtype_add_sum_subtype long] at hread
    exact le_trans (le_add_of_nonneg_left (by positivity)) hread
  have ht' : 0 ≤ t := by rw [ht]; positivity
  obtain ⟨S, hsi, hs, hl⟩ := thin_color (fun j : J => D j) I hB
    (fun j => le_of_not_gt j.property) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlight
      (by positivity)) hsmall)
  let G (j : Fin N) (y : Bits Y) := F j (arguments P j y)
  let v (y : Bits Y) := w (A y) * ∏ j : H, G j y
  have hv (y : Bits Y) : ‖v y‖ ≤ 1 := by
    rw [show v y = w (A y) * ∏ j : H, G j y from rfl, norm_mul, norm_prod]
    have he (j : H) : ‖G j y‖ = 1 := sixth_unit (hF _ _)
    simpa only [he, prod_const_one, mul_one] using hw (A y)
  have hinv (y x : Bits Y) : v (y + φ x) = v y := by
    have eq : A (φ x) = 0 := by
      funext l; exact hz x (Sum.inl l) (mem_univ _)
    unfold v
    rw [map_add, eq, add_zero]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have ej : arguments P j (φ x) = 0 := by
      funext p; exact hz x (Sum.inr (j,p)) (mem_univ _)
    unfold G
    rw [map_add, ej, add_zero]
  have localG (j : J) : LocalOn S r (G j) :=
    ⟨D j, hl j, fun x y hxy => congrArg (F j) (arguments_eq P j x y hxy)⟩
  have expand (y : Bits Y) : w (A y) * (ZMod.stdAddChar (weight y) * productPhase P F y) =
      v y * (ZMod.stdAddChar (weight y) * ∏ j : J, G j y) := by
    change w (A y) * (ZMod.stdAddChar (weight y) * ∏ j, G j y) = _
    rw [← Fintype.prod_subtype_mul_prod_subtype long]
    unfold v
    ring
  simp_rw [expand]
  refine (kernel_decay φ v hv hinv S (fun x i h => hφ x i (hsi h)) r
    (fun j : J => G j) (fun _ _ => hF _ _) localG).trans ?_
  rw [exp_le_exp, neg_le_neg_iff]
  have hm' : (Fintype.card Y : ℝ) ≤ 2 * ((B : ℝ) * S.card) := by
    exact_mod_cast hmass.trans (Nat.mul_le_mul_left 2 hs)
  have hgap := fifthGap_pos
  field_simp
  nlinarith

end
end WiredThresholds
