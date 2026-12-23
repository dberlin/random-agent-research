import FloorsExample

namespace Floors.Matching
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def Charges (p : Gate I) (x : I → Bool) (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∀ y, p y ≠ p x → 1 ≤ ∑ i ∈ diff x y, w i

def Budget (p : Gate I) (x : I → Bool) (C : ℝ) :=
  ∃ w, Charges p x w ∧ ∑ i, w i ≤ C

theorem diff_nonempty {x y : I → Bool} (ne : x ≠ y) : (diff x y).Nonempty := by
  by_contra h
  apply ne; funext i; by_contra hi
  exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem diff_triangle (x y z : I → Bool) : #(diff y z) ≤ #(diff x y) + #(diff x z) := by
  classical
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp [diff] at hi ⊢
  by_cases e : x i = y i
  · exact Or.inr (e ▸ hi)
  · exact Or.inl e

variable {k j : ℕ} {P : Gate (Fin k)}

theorem RowOK.unique_near (a : RowOK j P) {x y z} (hy : P y = true) (hz : P z = true)
    (dy : 2 * #(diff x y) < j) (dz : 2 * #(diff x z) < j) : y = z := by
  by_contra ne
  have := (a.separated _ _ hy hz ne).trans (diff_triangle x y z)
  omega

theorem row_fractional (a : RowOK j P) (hj : 3 ≤ j) (hk : k = 100*j)
    (x) (hx : P x = false) : Budget P x 201 := by
  have jp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have near : ∃ r : Fin k, ∀ y, P y = true → 2 * #(diff x y) < j → r ∈ diff x y := by
    by_cases h : ∃ z, P z = true ∧ 2 * #(diff x z) < j
    · obtain ⟨z,hz,dz⟩ := h
      have ne : x ≠ z := fun e => Bool.false_ne_true (hx.symm.trans (e ▸ hz))
      obtain ⟨r,hr⟩ := diff_nonempty ne
      exact ⟨r,fun y hy dy => (a.unique_near hz hy dz dy) ▸ hr⟩
    · exact ⟨⟨0,by omega⟩,fun y hy dy => False.elim (h ⟨y,hy,dy⟩)⟩
  obtain ⟨r,hr⟩ := near
  let w := fun i => (2 : ℝ)/j + if i = r then 1 else 0
  have nn (i) : 0 ≤ w i := by unfold w; split <;> positivity
  refine ⟨w,⟨nn,?_⟩,?_⟩
  · intro y ne
    rw [hx] at ne
    simp at ne
    by_cases h : 2 * #(diff x y) < j
    · apply le_trans _ (single_le_sum (fun i _ => nn i) (hr y ne h))
      simp [w,show (0 : ℝ) ≤ 2 / j by positivity]
    · have le : (j : ℝ) ≤ 2 * #(diff x y) := by exact_mod_cast le_of_not_gt h
      calc
        1 ≤ #(diff x y) * ((2 : ℝ)/j) := by
          rw [← mul_div_assoc,le_div_iff₀ jp]; linarith
        _ = ∑ _i ∈ diff x y, (2 : ℝ)/j := by simp
        _ ≤ _ := sum_le_sum fun i _ => by unfold w; split <;> simp
  · have e : (k : ℝ) = 100 * j := by exact_mod_cast hk
    simp only [w,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq',mem_univ,ite_true,e,← mul_div_assoc]
    apply le_of_eq
    rw [show (100:ℝ) * j * 2 = 200 * j by ring,mul_div_cancel_right₀ _ jp.ne']
    norm_num

theorem sum_diff_product (x y : I × J → Bool) (w : I × J → ℝ) :
    ∑ z ∈ diff x y, w z = ∑ i, ∑ l ∈ diff (row x i) (row y i), w (i,l) := by
  unfold diff
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_filter]
  rfl

theorem G_fractional (a : RowOK j P) (hj : 3 ≤ j) (hk : k = 100*j) (x) :
    Budget (G P) x (201*k) := by
  cases hx : G P x with
  | false =>
    choose w hw hc using fun i => row_fractional a hj hk _ (G_false.mp hx i)
    refine ⟨fun z => w z.1 z.2,⟨fun z => (hw z.1).1 z.2,?_⟩,?_⟩
    · intro y ne
      rw [hx] at ne; simp at ne
      obtain ⟨i,hi⟩ := G_true.mp ne
      rw [sum_diff_product]
      apply le_trans _ (single_le_sum (fun l _ => sum_nonneg fun t _ => (hw l).1 t) (mem_univ i))
      exact (hw i).2 _ (by rw [hi,G_false.mp hx i]; decide)
    · rw [Fintype.sum_prod_type]
      apply le_trans (sum_le_sum fun i _ => hc i)
      simp [mul_comm]
  | true =>
    obtain ⟨i,hi⟩ := G_true.mp hx
    refine ⟨fun z => if z.1 = i then 1 else 0,⟨fun z => by by_cases h : z.1 = i <;> simp [h],?_⟩,?_⟩
    · intro y ne
      rw [hx] at ne; simp at ne
      have hn : row x i ≠ row y i := by
        intro he; rw [he,G_false.mp ne i] at hi; contradiction
      obtain ⟨l,hl⟩ := diff_nonempty hn
      have hm : (i,l) ∈ diff x y := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩
      apply le_trans _ (single_le_sum (s := diff x y)
        (f := fun z => if z.1 = i then (1:ℝ) else 0) (fun _ _ => by split <;> simp) hm)
      simp
    · rw [Fintype.sum_prod_type]
      rw [sum_eq_single i]
      · simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      · intro r _ ne; simp [ne]
      · simp

theorem plug_fractional {p : Gate I} {q : Gate J} {A B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ x, Budget p x A) (hq : ∀ x, Budget q x B) (x) :
    Budget (plug p q) x (A*B) := by
  obtain ⟨w,hw,cw⟩ := hp (outputs q x)
  choose v hv cv using fun i => hq (row x i)
  refine ⟨fun z => w z.1 * v z.1 z.2,⟨fun z => mul_nonneg (hw.1 _) ((hv _).1 _),?_⟩,?_⟩
  · intro y ne
    apply le_trans (hw.2 (outputs q y) ne)
    rw [sum_diff_product]
    unfold diff
    rw [sum_filter]
    apply sum_le_sum
    intro i _
    change _ ≤ ∑ l ∈ diff (row x i) (row y i), w i * v i l
    rw [← mul_sum]
    split
    · next h => exact le_mul_of_one_le_right (hw.1 i) ((hv i).2 _ (Ne.symm h))
    · exact mul_nonneg (hw.1 _) (sum_nonneg fun _ _ => (hv i).1 _)
  · rw [Fintype.sum_prod_type]
    apply le_trans _ (mul_le_mul_of_nonneg_right cw hb)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    change ∑ l, w i * v i l ≤ _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (cv i) (hw.1 i)

theorem f_fractional (a : RowOK j P) (hj : 3 ≤ j) (hk : k = 100*j) (x) :
    Budget (f P) x (201^2 * k^2) := by
  rw [← mul_pow,sq]
  apply plug_fractional (by positivity) (G_fractional a hj hk)
  intro y
  obtain ⟨v,⟨nn,hv⟩,cv⟩ := G_fractional a hj hk y
  exact ⟨v,⟨nn,fun z ne => hv z (fun e => ne (congrArg Bool.not e))⟩,cv⟩

end
end Floors.Matching
