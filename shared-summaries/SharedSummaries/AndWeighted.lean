module
public import SharedSummaries.AndCircuit
public import SharedSummaries.AndWalsh

@[expose] public section
noncomputable section
namespace SharedSummaries.AND
open Finset Module
open scoped Classical
variable {n s m b : ℕ}

/-- The nonzero Walsh coefficients all transform by the same sign on
shifts in the kernel of the raw forms. -/
theorem shift_rule {f : Word n → ℝ} {a : Word n} (ha : hat f a ≠ 0)
    (d : Word n) (c : ℝ) (he : ∀ x, f (x+d) = f x * c) : chi a d = c := by
  have h := Fintype.sum_equiv (Equiv.addRight d)
    (fun x => (f x * chi a x) * c) (fun x => (f x * chi a x) * chi a d) (by
      intro x; rw [Equiv.coe_addRight,he,chi_add];
      linear_combination -f x * c * chi a x * (chi_sq a d))
  rw [← sum_mul,← sum_mul] at h
  apply mul_left_cancel₀ ha
  unfold hat; rw [div_mul_eq_mul_div, div_mul_eq_mul_div,h]

/-- Select coordinates whose images span the raw form range. Agreement
there and on the kernel determines a frequency on every unit vector. -/
theorem pivots (R : Word n →ₗ[Bit] AndCircuit.Readings s) (S : Finset (Word n))
    (hk : ∀ a ∈ S, ∀ b ∈ S, ∀ d, R d = 0 → chi a d = chi b d) :
    ∃ I : Finset (Fin n), I.card ≤ 2*s ∧ Set.InjOn (fun a : Word n => fun i : I => a i) S := by
  let col := fun i => R (Pi.single i 1)
  obtain ⟨T,hT,hspan,hli⟩ := exists_linearIndependent Bit (Set.range col)
  have hs : Fintype.card T ≤ 2*s := by
    simpa only [AndCircuit.Readings,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
      using hli.fintype_card_le_finrank
  choose pick hp using (fun t : T => hT t.property)
  let I := univ.image pick
  have hi : I.card ≤ 2*s := card_image_le.trans ((card_univ.trans_le hs))
  refine ⟨I,hi,?_⟩
  intro a ha b hb he
  have lift (y : AndCircuit.Readings s) (hy : y ∈ Submodule.span Bit T) :
      ∃ d, R d = y ∧ chi a d = chi b d := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      let i := pick ⟨y,hy⟩
      have hi : i ∈ I := mem_image.mpr ⟨⟨y,hy⟩,mem_univ _,rfl⟩
      have h : a i = b i := congrFun he ⟨i,hi⟩
      exact ⟨Pi.single i 1,hp ⟨y,hy⟩,by rw [chi_one,chi_one,h]⟩
    | zero => exact ⟨0,map_zero _,by simp [chi]⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,rfl,hu⟩ := hx; obtain ⟨v,rfl,hv⟩ := hy
      exact ⟨u+v,map_add _ _ _,by rw [chi_add,chi_add,hu,hv]⟩
    | smul r x _ hx =>
      rcases bit_cases r with rfl|rfl
      · exact ⟨0,by simp,by simp [chi]⟩
      · simpa using hx
  funext i
  have hm : col i ∈ Submodule.span Bit T := by rw [hspan]; exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨d,hd,heq⟩ := lift _ hm
  have hh := hk a ha b hb (Pi.single i 1-d) (by rw [map_sub,hd]; exact sub_self _)
  have h : chi a (Pi.single i 1) = chi b (Pi.single i 1) := by
    rw [← sub_add_cancel (Pi.single i (1:Bit)) d,chi_add,chi_add,hh,heq]
  rw [chi_one,chi_one] at h
  rcases bit_cases (a i) with h1|h1 <;> rcases bit_cases (b i) with h2|h2 <;>
    simp [h1,h2,sign] at h ⊢ <;> linarith

/-- Summing the weight over an injective projection costs one factor
`1+σ²` per pivot, instead of one factor 2. -/
theorem weight_sum (I : Finset (Fin n)) (S : Finset (Word n))
    (hi : Set.InjOn (fun a : Word n => fun i : I => a i) S) :
    (∑ a ∈ S, (σ^zeros a)^2) ≤ (1+σ^2)^I.card := by
  let r : Word n → (I → Bit) := fun a i => a i
  let w := fun z : Bit => if z = 0 then σ^2 else (1:ℝ)
  have hs : (∑ z, w z) = 1+σ^2 := by
    have he : (univ : Finset Bit) = {0,1} := by ext z; simp; exact bit_cases _
    rw [he]; simp [w,add_comm]
  calc
    _ ≤ ∑ a ∈ S, ∏ i : I, w (r a i) := by
      refine sum_le_sum fun a _ => ?_
      have he : (∏ i : I, w (r a i)) = (σ^2)^((univ.filter fun i : I => a i = 0).card) := by
        unfold w r; rw [← prod_filter, prod_const]
      rw [he, ← pow_mul, mul_comm, pow_mul]
      apply pow_le_pow_of_le_one (sq_nonneg _) (by nlinarith [sigma_pos,sigma_lt_one])
      exact card_le_card_of_injOn (fun i : I => i.val)
        (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) (fun _ _ _ _ h => Subtype.ext h)
    _ = ∑ a ∈ S.image r, ∏ i, w (a i) := by rw [sum_image (show Set.InjOn r S from hi)]
    _ ≤ ∑ a : I → Bit, ∏ i, w (a i) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro a _ _; apply prod_nonneg; intro i _; unfold w; split <;> positivity
    _ = _ := by rw [← Fintype.prod_sum (fun _ : I => w)]; simp [hs]

theorem weighted_norm (R : Word n →ₗ[Bit] AndCircuit.Readings s) (f : Word n → ℝ)
    (hf : ∀ x, f x ^ 2 = 1) (hd : ∀ d, R d = 0 → ∃ c, ∀ x, f (x+d) = f x * c) :
    ∑ a, |hat f a| * σ^zeros a ≤ (1+σ^2)^s := by
  let S := univ.filter fun a => hat f a ≠ 0
  have hk : ∀ a ∈ S, ∀ b ∈ S, ∀ d, R d = 0 → chi a d = chi b d := by
    intro a ha b hb d h
    obtain ⟨c,hc⟩ := hd d h
    exact (shift_rule (mem_filter.mp ha).2 d c hc).trans (shift_rule (mem_filter.mp hb).2 d c hc).symm
  obtain ⟨I,hI,hi⟩ := pivots R S hk
  have hS : (∑ a ∈ S, |hat f a|^2) ≤ 1 := by
    simp only [sq_abs]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [parseval]; simp [hf]
  have h := sum_mul_sq_le_sq_mul_sq S (fun a => |hat f a|) (fun a => σ^zeros a)
  rw [← sum_subset (s₁ := S) (subset_univ _) (by intro a _ ha; simp [S] at ha; simp [ha])]
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul hS (weight_sum I S hi) (by positivity) zero_le_one).trans ?_)
  rw [one_mul,← pow_mul, mul_comm s]
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg σ]) hI

theorem apply_walsh (f : Word (2*b) → ℝ) (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ a : Word (2*b), |discrepancy b (chi a) g| ≤ B * σ^zeros a)
    (hn : (∑ a, |hat f a| * σ^zeros a) ≤ (1+σ^2)^s) :
    |discrepancy b f g| ≤ B*(1+σ^2)^s := by
  have h : discrepancy b f g = ∑ a, hat f a * discrepancy b (chi a) g := by
    let H := fun x : Word (2*b) => ∑ p ∈ primes b, g p * ((if p ∣ value x then 1 else 0) - 1/(p:ℝ))
    change (∑ x, f x * H x) / (2:ℝ)^(2*b) =
      ∑ a, hat f a * ((∑ x, chi a x * H x) / (2:ℝ)^(2*b))
    simp only [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc,← sum_mul,inversion]
  rw [h]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hn hB))
  rw [mul_sum]
  exact sum_le_sum fun a _ => by rw [abs_mul,mul_left_comm B]; exact mul_le_mul_of_nonneg_left (hw a) (abs_nonneg _)

#print axioms weighted_norm
#print axioms apply_walsh
end SharedSummaries.AND
