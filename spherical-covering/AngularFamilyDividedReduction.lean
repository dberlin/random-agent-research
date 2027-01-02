module

public import AngularFamilyDividedContraction

/-! It suffices to compare only the 176-term input, keeping every
coefficient produced by the external x and both synthetic divisions. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open Finset Radial Divided.Tail

private def Box (p : Tensor) := ∀ l a j, 32 ≤ a ∨ 177 ≤ j → p l a j = 0

private lemma rejected {a i : ℕ} (h : 32 ≤ a ∨ 177 ≤ i) (l : ℕ) (f g : ℕ → ℝ)
    {d : ℕ} (hd : d ≤ 31) : atom f d (cut g) l a i = 0 := by
  unfold atom
  split
  · rw [cut,ite_eq_right (by omega),mul_zero,zero_mul]
  · rfl

private lemma no_correction {a i k : ℕ} (h : 32 ≤ a ∨ 177 ≤ i) (l j : ℕ) (hk : k < 31) :
    shortCorrection k j l a i = 0 := by
  dsimp only [shortCorrection]
  rw [rejected h _ _ _ (by omega),sub_zero,atom]
  split
  · rw [shift,ite_eq_left (by omega),cut,ite_eq_right (by omega),mul_zero,zero_mul]
  · rfl

private lemma boxD : Box shortRawD := by
  intro l a i h
  rw [shortRawD,rejected h _ _ _ (by decide),rejected h _ _ _ (by decide),sub_zero,zero_add]
  refine sum_eq_zero fun k hk => sum_eq_zero fun j _ => ?_
  have hk' := mem_range.mp hk
  rw [rejected h _ _ _ (by omega),rejected h _ _ _ (by omega),no_correction h _ _ hk',
    sub_zero,sub_zero]

private lemma boxE : Box shortRawE := by
  intro l a i h
  unfold shortRawE
  refine sum_eq_zero fun k hk => sum_eq_zero fun j _ => ?_
  have hk' := mem_range.mp hk
  rw [rejected h _ _ _ (by omega),rejected h _ _ _ (by omega),no_correction h _ _ hk',
    mul_zero,sub_zero,add_zero]

private lemma rect_eq {p : Tensor} (hp : Box p) : rect p = p := by
  funext l a j
  rw [rect]
  split
  · rfl
  · exact (hp l a j (by omega)).symm

private lemma supported (p : Tensor) : Supported (rect p) := by
  intro l a j hj
  rw [rect,ite_eq_right (by omega)]

theorem D_loss (n : ℕ) : distance n D shortD ≤ 0.001 := by
  change distance n (divide (divide (rect rawD))) (divide (divide shortRawD)) ≤ _
  rw [← rect_eq boxD]
  exact (contraction (supported rawD).divide (supported shortRawD).divide n).trans
    ((contraction (supported rawD) (supported shortRawD) n).trans
      ((Tail.restrict _ _ n).trans (rawD_loss n)))

theorem E_loss (n : ℕ) : distance n E shortE ≤ 0.001 := by
  change distance n (divide (rect rawE)) (divide shortRawE) ≤ _
  rw [← rect_eq boxE]
  exact (contraction (supported rawE) (supported shortRawE) n).trans
    ((Tail.restrict _ _ n).trans (rawE_loss n))

/-- Division moves powers from y to u; it cannot raise total degree. -/
private def Triangle (p : Tensor) := ∀ l a j, 208 ≤ a+j ∨ 177 ≤ j → p l a j = 0

private lemma triangle {p : Tensor} (hp : Box p) : Triangle p :=
  fun l a j h => hp l a j (by omega)

private lemma tri_div {p : Tensor} (hp : Triangle p) : Triangle (divide p) := by
  intro l a j h
  unfold divide Division.quotient
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [hp _ _ _ (by omega),mul_zero]

theorem shortD_zero (l a j : ℕ) (h : 208 ≤ a+j ∨ 177 ≤ j) : shortD l a j = 0 :=
  tri_div (tri_div (triangle boxD)) l a j h

theorem shortE_zero (l a j : ℕ) (h : 208 ≤ a+j ∨ 177 ≤ j) : shortE l a j = 0 :=
  tri_div (triangle boxE) l a j h

variable {dr dx n : ℕ} {p s : Tensor} {q : Mid.Powers}

private lemma padded_cost (hr : dr < 208) (hx : dx < 177) (hn : 208 ≤ n)
    (h : Triangle s) (hc : ShortCharge dr dx s q) : distance n s (padded dr dx q) ≤ 0.022 := by
  refine le_trans (sum_le_sum fun l _ => ?_) hc
  rw [← sum_subset (range_mono hn) (f := fun a => ∑ j ∈ range 1123,
    |s l a j-padded dr dx q l a j|) (by
      intro a _ ha
      have h₀ := mt mem_range.mpr ha
      exact sum_eq_zero fun j _ => by rw [h l a j (by omega),padded,ite_eq_right (by omega),sub_zero,abs_zero])]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_subset (range_mono (by decide : 177 ≤ 1123))
    (f := fun j => |s l a j-padded dr dx q l a j|) (by
      intro j _ hj
      have h₀ := mt mem_range.mpr hj
      rw [h l a j (by omega),padded,ite_eq_right (by omega),sub_zero,abs_zero])]

private lemma full (hr : dr < 208) (hx : dx < 177) (hn : 208 ≤ n) (hl : q.length ≤ 54)
    (h : Triangle s) (ht : distance n p s ≤ 0.001) (hc : ShortCharge dr dx s q) :
    Charge dr dx n p q := by
  refine ⟨hr.trans_le hn,by omega,hl,?_⟩
  refine le_trans ?_ ((add_le_add ht (padded_cost hr hx hn h hc)).trans (by norm_num :
    (0.001:ℝ)+0.022 ≤ 0.0249))
  simp only [distance,← sum_add_distrib]
  refine sum_le_sum fun l _ => sum_le_sum fun a _ => sum_le_sum fun j _ => ?_
  exact abs_sub_le _ _ _

theorem D_charge (hr : dr < 208) (hx : dx < 177) (hl : q.length ≤ 54)
    (hc : ShortCharge dr dx shortD q) : Charge dr dx 2278 D q :=
  full hr hx (by decide) hl shortD_zero (D_loss _) hc

theorem E_charge (hr : dr < 208) (hx : dx < 177) (hl : q.length ≤ 54)
    (hc : ShortCharge dr dx shortE q) : Charge dr dx 1155 E q :=
  full hr hx (by decide) hl shortE_zero (E_loss _) hc

/-- Complete middle-band error interface at the proposed tensor sizes. -/
theorem transfer_short {d e : Mid.Powers} (hd : d.length ≤ 54) (he : e.length ≤ 54)
    (hD : ShortCharge 76 100 shortD d) (hE : ShortCharge 76 100 shortE e) : Mid.Fits 76 100 d e :=
  transfer (D_charge (by decide) (by decide) hd hD) (E_charge (by decide) (by decide) he hE)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
