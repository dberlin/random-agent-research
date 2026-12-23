import FloorsExampleSensitivity

namespace Floors.Matching
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The members are sets of changed coordinates, not the resulting inputs. -/
def Packing (p : Gate I) (x : I → Bool) (B : Finset (Finset I)) :=
  (∀ D ∈ B, ∃ y, p y ≠ p x ∧ diff x y = D) ∧
  ∀ D ∈ B, ∀ E ∈ B, ∀ i ∈ D, i ∈ E → D = E

theorem singleton_packing (p : Gate I) (x : I → Bool) :
    ∃ B, Packing p x B ∧ #B = #(pivots p x) := by
  refine ⟨(pivots p x).image (fun i => {i}),⟨?_,?_⟩,card_image_of_injective _ ?_⟩
  · intro D h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨toggle x i,mem_pivots.mp hi,diff_toggle _ _⟩
  · intro D h E g i hi he
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    obtain ⟨v,_,rfl⟩ := mem_image.mp g
    simp_all
  · intro i l e; simpa using e

theorem packing_bound {p : Gate I} {x B w} (h : Packing p x B) (hw : Charges p x w) :
    (#B : ℝ) ≤ ∑ i, w i := by
  calc
    _ = ∑ _D ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ D ∈ B, ∑ i ∈ D, w i := by
      apply sum_le_sum; intro D hd
      obtain ⟨y,hy,rfl⟩ := h.1 D hd
      exact hw.2 _ hy
    _ = ∑ i, ∑ D ∈ B, if i ∈ D then w i else 0 := by
      rw [sum_comm]
      apply sum_congr rfl; intro D _; rw [← sum_filter]; simp
    _ ≤ _ := by
      apply sum_le_sum; intro i _
      by_cases e : ∃ D ∈ B, i ∈ D
      · obtain ⟨D,hd,hi⟩ := e
        rw [sum_eq_single D]
        · simp [hi]
        · intro E he ne; exact ite_eq_right fun hh => ne (h.2 E he D hd i hh hi)
        · simp [hd]
      · push Not at e; rw [sum_eq_zero fun D hd => ite_eq_right (e D hd)]; exact hw.1 _

variable {k j : ℕ} {P : Gate (Fin k)}

theorem f_packing (a : RowOK j P) (hj : 3 ≤ j) (hk : k = 100*j) (b : Bool) :
    (∃ x B, f P x = b ∧ Packing (f P) x B ∧ #B = k^2 ∧
       ∀ w, Charges (f P) x w → (k:ℝ)^2 ≤ ∑ i, w i) ∧
    ∀ x B, Packing (f P) x B → #B ≤ 201^2 * k^2 := by
  constructor
  · obtain ⟨x,hx,e⟩ := (f_sensitivity a hj b).2
    obtain ⟨B,hB,hc⟩ := singleton_packing (f P) x
    refine ⟨x,B,hx,hB,hc.trans e,?_⟩
    intro w hw
    have h := packing_bound hB hw
    rw [hc,e] at h; exact_mod_cast h
  · intro x B hB
    obtain ⟨w,hw,cw⟩ := f_fractional a hj hk x
    exact_mod_cast (packing_bound hB hw).trans cw

/-- The square of the ordinary cost dominates the cube of one *uniform*
fractional budget, so no attainment of a fractional optimum is required. -/
theorem f_separation (a : RowOK j P) (hj : 3 ≤ j) (hk : k = 100*j) :
    ∃ A : ℕ, (∀ x, Budget (f P) x A) ∧
      (∀ x B, Packing (f P) x B → #B ≤ A) ∧
      ∀ x S, Forces (f P) x S → A^3 < (201^3 * 100^2 * #S)^2 := by
  refine ⟨201^2 * k^2,fun x => ?_,(f_packing a hj hk false).2,?_⟩
  · have h := f_fractional a hj hk x
    norm_num at h ⊢
    exact h
  · intro x S h
    calc
      _ = (201^3 * 100^2 * (k * j^2))^2 := by rw [hk]; ring
      _ < _ := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left (f_lower a hj h) (by positivity))
        (by decide)

end
end Floors.Matching
