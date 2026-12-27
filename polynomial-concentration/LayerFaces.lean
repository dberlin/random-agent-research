module

public import LayerStable
public import LayerWitness

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators

variable {I : Type*} [DecidableEq I] [Fintype I] {A B : Finset I} {j r d : ℕ}

/-- Unnormalized symmetric Walsh sum, including level zero. -/
def sym (A : Finset I) (r : ℕ) (x : Cube I) := ∑ S ∈ A.powersetCard r, walsh S x

def point (A : Finset I) (x : Cube I) := ∑ S ∈ A.powerset, walsh S x

omit [Fintype I] [DecidableEq I] in
theorem point_value (A : Finset I) (x : Cube I) :
    point A x = ∏ i ∈ A, (1 + (if x i then (-1:ℝ) else 1)) := by
  rw [prod_one_add]; rfl

omit [Fintype I] [DecidableEq I] in
theorem point_ne (A : Finset I) : point A ≠ 0 := by
  intro h
  have he := congrFun h (fun _ => false)
  simp [point_value] at he

omit [DecidableEq I] in
theorem point_poly (A : Finset I) : Poly univ A.card (point A) := by
  unfold point
  apply polySum
  intro T hT
  simpa only [smul_eq_mul,mul_one] using Poly.term (s := univ) T (subset_univ _)
    (card_le_card (mem_powerset.mp hT)) (1:ℝ)

omit [DecidableEq I] in
theorem sym_poly (A : Finset I) (r : ℕ) : Poly univ r (sym A r) := by
  unfold sym
  apply polySum
  intro T hT
  simpa only [smul_eq_mul,mul_one] using Poly.term (s := univ) T (subset_univ _)
    (mem_powersetCard.mp hT).2.le (1:ℝ)

omit [Fintype I] [DecidableEq I] in
theorem sym_at_point (x : Cube I) (h : point A x ≠ 0) (r : ℕ) : sym A r x = A.card.choose r := by
  have he (i) (hi : i ∈ A) : x i = false := by
    by_contra! hx
    apply h
    rw [point_value]
    exact prod_eq_zero hi (by simp [hx])
  have hw (S) (hs : S ∈ A.powersetCard r) : walsh S x = 1 :=
    prod_eq_one fun i hi => by simp [he i ((mem_powersetCard.mp hs).1 hi)]
  rw [sym,sum_congr rfl hw,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]

theorem coeff_sum_scalar {J : Type*} (A : Finset J) (f : J → Cube I → ℝ) (S : Finset I) :
    coeff (fun x => ∑ i ∈ A, f i x) S = ∑ i ∈ A, coeff (f i) S := by
  simp only [coeff,smul_sum]
  rw [sum_comm]

theorem coeff_sym (A : Finset I) (r : ℕ) (S : Finset I) :
    coeff (sym A r) S = if S ∈ A.powersetCard r then 1 else 0 := by
  have hw (T : Finset I) : coeff (walsh T) S = if S = T then 1 else 0 := by
    simpa using coeff_term T S (1:ℝ)
  unfold sym
  rw [coeff_sum_scalar]
  simp only [hw,sum_ite_eq]

omit [Fintype I] in
theorem faceHit (A : Finset I) (r : ℕ) (i : I) :
    ((A.powersetCard r).filter fun S => i ∈ S).card =
      if i ∈ A then (A.card-1).choose (r-1) * (if r = 0 then 0 else 1) else 0 := by
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,mul_one]
      rw [← card_erase_of_mem hi,← card_powersetCard]
      refine card_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_
      · intro S hs
        obtain ⟨hs,hi⟩ := mem_filter.mp hs
        obtain ⟨hS,hc⟩ := mem_powersetCard.mp hs
        exact mem_powersetCard.mpr ⟨erase_subset_erase _ hS,by rw [card_erase_of_mem hi,hc,Nat.add_sub_cancel]⟩
      · intro T ht
        obtain ⟨hT,hc⟩ := mem_powersetCard.mp ht
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hT.trans (erase_subset ..)),
          by rw [card_insert_of_notMem (notMem_mono hT (notMem_erase _ _)),hc]⟩,mem_insert_self ..⟩
      · exact fun _ hS => insert_erase (mem_filter.mp hS).2
      · exact fun _ hT => erase_insert (notMem_mono (mem_powersetCard.mp hT).1 (notMem_erase _ _))
  rw [ite_eq_right hi,card_eq_zero,filter_eq_empty_iff]
  exact fun S hs hiS => hi ((mem_powersetCard.mp hs).1 hiS)

omit [Fintype I] in
theorem hits_ratio (A : Finset I) (r : ℕ) (i : I) (hi : i ∈ A) :
    A.card * ((A.powersetCard r).filter fun S => i ∈ S).card = r * A.card.choose r := by
  rw [faceHit,ite_eq_left hi]
  cases r with
  | zero => simp
  | succ r =>
    have hc := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [hn]
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte,mul_one]
    exact (Nat.add_one_mul_choose_eq n r).trans (mul_comm _ _)

theorem tail_eq {F : Cube I → ℝ} (hf : Poly univ d F) (j : ℕ) :
    tail F j d ^ 2 = ∑ S : Finset I with j ≤ S.card, w F S := by
  rw [tail,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [L_sq,level,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_eq]
  by_cases hs : S.card ≤ d
  · simp [hs]
  simp [w,coeff_degree hf S (lt_of_not_ge hs)]

end Layer
#print axioms Layer.hits_ratio
