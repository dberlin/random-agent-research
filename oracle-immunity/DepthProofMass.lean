module
public import DepthProofTwo

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset Function
open scoped Classical
variable {α ι : Type}

def mass [Fintype α] (p : α → ℝ) (D : α → Prop) : ℝ := ∑ a, p a * ind (D a)

theorem mass_nonneg [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (D : α → Prop) :
    0 ≤ mass p D := sum_nonneg (fun _ _ => mul_nonneg (hp _) (ind_pos _))

theorem mass_mono [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {D E : α → Prop}
    (h : ∀ a, D a → E a) : mass p D ≤ mass p E := by
  apply sum_le_sum
  intro a _
  by_cases ha : D a
  · rw [ind_yes ha,ind_yes (h a ha)]
  · rw [ind_no ha,mul_zero]; exact mul_nonneg (hp _) (ind_pos _)

theorem mass_split [Fintype α] (p : α → ℝ) (D E : α → Prop) :
    mass p D = mass p (fun a => D a ∧ E a) + mass p (fun a => D a ∧ ¬E a) := by
  unfold mass; rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _; by_cases h : E a <;> simp [h]

theorem mass_union [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {D : α → Prop}
    (s : Finset ι) (E : ι → α → Prop) (h : ∀ a, D a → ∃ i ∈ s, E i a)
    {b : ℝ} (hb : ∀ i ∈ s, mass p (E i) ≤ b) : mass p D ≤ s.card * b :=
  (mass_mono hp h).trans (union_bound _ hp s E b hb)

theorem mass_fibers [Fintype α] [Fintype ι] (p : α → ℝ) (D : α → Prop) (f : α → ι) :
    mass p D = ∑ i, mass p (fun a => f a = i ∧ D a) := by
  unfold mass; rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : D a <;> simp [h,ind,mul_ite]

variable [Fintype ι] [DecidableEq ι] [Fintype α]

theorem mass_exchange {p : ι → α → ℝ} (hp : ∀ i a, 0 ≤ p i a) (i : ι)
    (s t : α) (D E : (ι → α) → Prop)
    (h : ∀ x, x i = s → D x → E (Function.update x i t)) :
    p i t * mass (wt p) (fun x => x i = s ∧ D x) ≤
      p i s * mass (wt p) (fun x => x i = t ∧ E x) := by
  let g : (ι → α) → ι → α := fun x => Function.update x i (Equiv.swap s t (x i))
  have hg : Involutive g := by intro x; simp [g]
  unfold mass; rw [mul_sum,mul_sum,← Equiv.sum_comp (hg.toPerm g)
    (fun x => p i s * (wt p x * ind (x i = t ∧ E x)))]
  apply sum_le_sum
  intro x _
  by_cases hx : x i = s ∧ D x
  · have he : (hg.toPerm g) x = Function.update x i t := by change g x = _; simp [g,hx.1]
    rw [he,ind_yes hx,ind_yes (show Function.update x i t i = t ∧ E (Function.update x i t) from
      ⟨update_self ..,h x hx.1 hx.2⟩),mul_one,mul_one]
    have eq (y : ι → α) : wt p y = (∏ j ∈ univ.erase i, p j (y j)) * p i (y i) :=
      (prod_erase_mul _ _ (mem_univ i)).symm
    have eq' : (∏ j ∈ univ.erase i, p j (Function.update x i t j)) = ∏ j ∈ univ.erase i, p j (x j) :=
      prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
    rw [eq x,eq (Function.update x i t),eq',update_self,hx.1]; exact le_of_eq (by ring)
  · rw [ind_no hx,mul_zero,mul_zero]; exact mul_nonneg (hp _ _) (mul_nonneg (pos _ hp _) (ind_pos _))

/-- Charge every source state to its deterministic image, with a fiber bound. -/
theorem mass_charge {p : ι → α → ℝ} (hp : ∀ i a, 0 ≤ p i a) (i : ι)
    (T : α → α) (A : α → Prop) (D E : (ι → α) → Prop) (a b : ℝ) (hb : 0 ≤ b)
    (ha : ∀ t, mass (p i) (fun s => A s ∧ T s = t) ≤ a * p i t)
    (h : ∀ s, A s → p i (T s) * mass (wt p) (fun x => x i = s ∧ D x) ≤
      p i s * (b * mass (wt p) (fun x => x i = T s ∧ E x))) :
    mass (wt p) (fun x => A (x i) ∧ D x) ≤ a*b*mass (wt p) E := by
  let F (s : α) := mass (wt p) (fun x => x i = s ∧ D x)
  let G (t : α) := mass (wt p) (fun x => x i = t ∧ E x)
  have hG (t) : 0 ≤ G t := mass_nonneg (pos p hp) _
  have hz (s) (hs : p i s = 0) : F s = 0 := by
    unfold F mass
    apply sum_eq_zero
    intro x _
    by_cases hx : x i = s
    · rw [show wt p x = 0 from prod_eq_zero (mem_univ i) (hx ▸ hs),zero_mul]
    · simp [hx]
  have he : mass (wt p) (fun x => A (x i) ∧ D x) = mass F A := by
    rw [mass_fibers _ _ (fun x => x i)]
    apply sum_congr rfl
    intro s _
    by_cases hs : A s
    · rw [ind_yes hs,mul_one]; unfold F; congr 1; funext x; by_cases hx : x i = s <;> simp [hx,hs]
    · rw [ind_no hs,mul_zero]; unfold mass; apply sum_eq_zero; intro x _
      by_cases hx : x i = s <;> simp [hx,hs]
  rw [he,mass_fibers F A T,mass_fibers (wt p) E (fun x => x i),mul_sum]
  apply sum_le_sum
  intro t _
  let B := fun s => A s ∧ T s = t
  change mass F (fun s => T s = t ∧ A s) ≤ a * b * G t
  by_cases ht : p i t = 0
  · have he' : G t = 0 := by
      unfold G mass; apply sum_eq_zero; intro x _
      by_cases hx : x i = t
      · rw [show wt p x = 0 from prod_eq_zero (mem_univ i) (hx ▸ ht),zero_mul]
      · simp [hx]
    rw [he',mul_zero]
    apply le_of_eq; apply sum_eq_zero; intro s _
    by_cases hs : T s = t ∧ A s
    · have hv := ha t
      rw [ht,mul_zero] at hv
      have hps := (single_le_sum (s := univ) (f := fun y => p i y * ind (A y ∧ T y = t))
        (fun y _ => mul_nonneg (hp _ _) (ind_pos _)) (mem_univ s)).trans hv
      rw [ind_yes (And.intro hs.2 hs.1),mul_one] at hps
      rw [hz s (le_antisymm hps (hp _ _)),zero_mul]
    · rw [ind_no hs,mul_zero]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (hp i t) (Ne.symm ht))
  calc
    _ ≤ mass (p i) B * (b*G t) := by
      unfold mass; rw [mul_sum,sum_mul]
      apply sum_le_sum
      intro s _
      by_cases hs : T s = t ∧ A s
      · rw [ind_yes hs,ind_yes (show B s from ⟨hs.2,hs.1⟩),mul_one,mul_one]
        rw [← hs.1]; exact h s hs.2
      · have hn : ¬ B s := fun h => hs ⟨h.2,h.1⟩
        rw [ind_no hs,ind_no hn,mul_zero,mul_zero,mul_zero,zero_mul]
    _ ≤ a * p i t * (b*G t) := mul_le_mul_of_nonneg_right (ha t) (mul_nonneg hb (hG t))
    _ = _ := by ring

#print axioms mass_charge
end Oracle.PH.Depth
end
