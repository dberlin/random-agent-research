import FloorsExample

namespace Floors.Matching
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def val (b : Bool) : ℝ := if b then 1 else 0
def sign (b : Bool) : ℝ := if b then 1 else -1
def chi (x : I → Bool) : ℝ := ∏ i, sign (x i)
def top (p : Gate I) : ℝ := ∑ x, chi x * val (p x)

omit [DecidableEq I] in
theorem chi_ne (x : I → Bool) : chi x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _; cases x i <;> simp [sign]

theorem chi_zero [Nonempty I] : ∑ x : I → Bool, chi x = 0 := by
  unfold chi
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ b => sign b)]
  obtain ⟨i⟩ := ‹Nonempty I›
  exact prod_eq_zero (mem_univ i) (by simp [sign])

theorem top_not [Nonempty I] (p : Gate I) : top (fun x => !(p x)) = -top p := by
  have e (b) : val (!b) = 1 - val b := by cases b <;> simp [val]
  simp only [top,e,mul_sub,mul_one,sum_sub_distrib,chi_zero,zero_sub]

theorem top_either [Nonempty I] : top (either : Gate I) ≠ 0 := by
  have e : top (fun x : I → Bool => !(either x)) = chi (fun _ : I => false) := by
    unfold top
    rw [sum_eq_single (fun _ : I => false)]
    · simp [val]
    · intro y _ hy
      have h : either y = true := by
        by_contra! hn; simp at hn; exact hy (funext hn)
      simp [h,val]
    · simp
  rw [top_not] at e
  exact fun h => chi_ne _ (by rw [← e,h,neg_zero])

theorem sign_fiber [Nonempty I] (p : Gate I) (b : Bool) :
    (∑ x, if p x = b then chi x else 0) = sign b * top p := by
  cases b
  · rw [show sign false = -1 by rfl,neg_one_mul,← top_not]
    unfold top; apply sum_congr rfl; intro x _; cases e : p x <;> simp [val,e]
  · rw [show sign true = 1 by rfl,one_mul]
    unfold top; apply sum_congr rfl; intro x _; cases p x <;> simp [val]

/-- Summing row by row keeps precisely the full coefficient of each child. -/
theorem top_plug [Nonempty J] (p : Gate I) (q : Gate J) :
    top (plug p q) = top p * top q ^ Fintype.card I := by
  let w := fun (y : I → Bool) (i : I) (u : J → Bool) => if q u = y i then chi u else 0
  have fiber (y) : (∑ u : I → J → Bool, ∏ i, w y i (u i)) = chi y * top q ^ Fintype.card I := by
    rw [← Fintype.prod_sum (κ := fun _ : I => J → Bool) (w y)]
    simp only [w,sign_fiber,prod_mul_distrib,prod_const,card_univ]
    rfl
  have collapse (u : I → J → Bool) : (∑ y, (∏ i, w y i (u i)) * val (p y)) =
      (∏ i, chi (u i)) * val (p (fun i => q (u i))) := by
    rw [sum_eq_single (fun i => q (u i))]
    · simp [w]
    · intro y _ ne
      have h : ¬ ∀ i, y i = q (u i) := fun e => ne (funext e)
      push Not at h
      obtain ⟨i,hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (by simp [w,Ne.symm hi]),zero_mul]
    · simp
  calc
    _ = ∑ u : I → J → Bool, (∏ i, chi (u i)) * val (p (fun i => q (u i))) := by
      apply Fintype.sum_equiv (Equiv.curry I J Bool)
      intro x; unfold chi; rw [Fintype.prod_prod_type]; rfl
    _ = ∑ u : I → J → Bool, ∑ y, (∏ i, w y i (u i)) * val (p y) := by simp_rw [collapse]
    _ = _ := by
      rw [sum_comm]
      unfold top
      rw [sum_mul]
      apply sum_congr rfl
      intro y _
      rw [← sum_mul,fiber]
      unfold top; ring

variable {k j : ℕ} {P : Gate (Fin k)}

omit [DecidableEq I] in
theorem chi_parity (x : I → Bool) : chi x = (-1:ℝ)^(Fintype.card I) * (-1:ℝ)^(#(ones x) % 2) := by
  have bit (b : Bool) : sign b = -1 * (if b = true then (-1:ℝ) else 1) := by
    cases b <;> simp [sign]
  have parity (n : ℕ) : (-1:ℝ)^n = (-1:ℝ)^(n%2) := by
    calc
      _ = (-1:ℝ)^(n%2 + 2 * (n/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  unfold chi
  simp only [bit,prod_mul_distrib,prod_const,card_univ]
  rw [← prod_filter (fun i => x i = true) (fun _ => (-1:ℝ)),prod_const]
  exact congrArg _ (parity _)

theorem top_row (a : RowOK j P) : top P ≠ 0 := by
  obtain ⟨w,hw⟩ := a.word
  let T := univ.filter fun x => P x = true
  have ht : 0 < #T := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have eq : top P = (#T : ℝ) * chi w := by
    calc
      _ = ∑ x ∈ T, chi x := by
        unfold top T; rw [sum_filter]
        apply sum_congr rfl; intro x _; cases P x <;> simp [val]
      _ = ∑ _x ∈ T, chi w := by
        apply sum_congr rfl; intro x hx
        rw [chi_parity,chi_parity w,a.parity _ _ (mem_filter.mp hx).2 hw]
      _ = _ := by simp
  rw [eq]; exact mul_ne_zero (by positivity) (chi_ne _)

theorem f_top (a : RowOK j P) (hj : 3 ≤ j) : top (f P) ≠ 0 := by
  have hk : 0 < k := by have := a.size; omega
  let _ : NeZero k := ⟨hk.ne'⟩
  have g : top (G P) ≠ 0 := by
    unfold G; rw [top_plug]
    exact mul_ne_zero top_either (pow_ne_zero _ (top_row a))
  unfold f inner
  rw [top_plug,top_not]
  exact mul_ne_zero g (pow_ne_zero _ (neg_ne_zero.mpr g))

end
end Floors.Matching
