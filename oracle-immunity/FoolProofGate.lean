module
public import FoolProofTransfer
public import FoolProofLMN

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset
open scoped Classical
variable {n l k w d m : ℕ}

def before (s : Finset (Test n)) (g : Test n) :=
  s.filter (fun h => Fintype.equivFin (Test n) h < Fintype.equivFin (Test n) g)

def remn (s : Finset (Test n)) (m : ℕ) : Fn n := fun x =>
  1 - ∑ g ∈ s, low m (nor (before s g)) x * val g x

def debt (s : Finset (Test n)) (m : ℕ) : Fn n := fun x =>
  ∑ g ∈ s, val g x * remn s m x ^ 2

theorem disjoint_witness (s : Finset (Test n)) (x : Cube n) (h : nor s x = false) :
    ∃ g ∈ s, val g x = 1 ∧ (∑ g ∈ s, val (nor (before s g)) x * val g x) = 1 := by
  have ne : (s.filter fun g => g x = true).Nonempty := by
    simpa [nor,Finset.Nonempty] using h
  obtain ⟨g,hg,hmin⟩ := exists_min_image _ (Fintype.equivFin _) ne
  obtain ⟨hg,hx⟩ := mem_filter.mp hg
  have hv : nor (before s g) x = true := by
    simp only [nor,decide_eq_true_eq]
    intro a ha
    obtain ⟨ha,hl⟩ := mem_filter.mp ha
    by_contra! he
    exact (not_lt.mpr (hmin _ (mem_filter.mpr ⟨ha,by simpa using he⟩))) hl
  refine ⟨g,hg,by simp [val,hx,bit],?_⟩
  rw [sum_eq_single_of_mem g hg]
  · simp [val,hv,hx,bit]
  intro a ha hn
  by_cases he : a x = true
  · have hh := hmin _ (mem_filter.mpr ⟨ha,he⟩)
    have hl := lt_of_le_of_ne hh (fun h => hn ((Fintype.equivFin _).injective h.symm))
    have hno : nor (before s a) x = false := by
      simp [nor]; exact ⟨g,mem_filter.mpr ⟨hg,hl⟩,hx⟩
    simp [val,hno,bit]
  · simp [val,he,bit]

theorem debt_spec (s : Finset (Test n)) (m : ℕ) (x : Cube n) :
    |val (nor s) x - remn s m x ^ 2| ≤ debt s m x ∧
    debt s m x ≤ (s.card : ℚ)^2 * ∑ g ∈ s,
      (val (nor (before s g)) x - low m (nor (before s g)) x)^2 := by
  by_cases h : nor s x = false
  · obtain ⟨g,hg,hv,he⟩ := disjoint_witness s x h
    have hn (a : Test n) (_ : a ∈ s) : 0 ≤ val a x * remn s m x ^ 2 := by
      cases e : a x <;> simp [val,bit,e,sq_nonneg]
    constructor
    · have hh := single_le_sum hn hg
      rw [hv,one_mul] at hh
      simpa [val,bit,h,abs_of_nonneg (sq_nonneg (remn s m x)),debt] using hh
    let δ := fun a => val (nor (before s a)) x - low m (nor (before s a)) x
    have er : remn s m x = ∑ a ∈ s, δ a * val a x := by
      unfold remn δ
      simp only [sub_mul,sum_sub_distrib,he]
    have hu : (∑ a ∈ s, val a x ^ 2) ≤ (s.card : ℚ) := by
      have hb (a : Test n) (_ : a ∈ s) : val a x ^ 2 ≤ 1 := by
        cases e : a x <;> simp [val,bit,e]
      simpa using sum_le_card_nsmul _ _ _ hb
    have hm : remn s m x ^ 2 ≤ (∑ a ∈ s, δ a ^ 2) * (s.card : ℚ) := by
      rw [er]
      exact (sum_mul_sq_le_sq_mul_sq s δ (fun a => val a x)).trans
        (mul_le_mul_of_nonneg_left hu (sum_nonneg (fun _ _ => sq_nonneg _)))
    have hb (a : Test n) (_ : a ∈ s) : val a x * remn s m x ^ 2 ≤ remn s m x ^ 2 := by
      cases e : a x <;> simp [val,bit,e,sq_nonneg]
    have hh := sum_le_card_nsmul _ _ _ hb
    rw [nsmul_eq_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (s.card : ℚ))).trans_eq
      (by unfold δ; ring))
  · have hz (g) (hg : g ∈ s) : val g x = 0 := by
      have he : nor s x = true := by simpa using h
      have h' := of_decide_eq_true he g hg
      simp [val,bit,h']
    have hd : debt s m x = 0 := sum_eq_zero (fun g hg => by rw [hz _ hg,zero_mul])
    have hr : remn s m x = 1 := by
      unfold remn
      rw [sum_eq_zero (fun g hg => by rw [hz g hg,mul_zero]),sub_zero]
    rw [hd,hr]
    refine ⟨by simp [val,bit,show nor s x = true by simpa using h],?_⟩
    exact mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))

theorem avg_debt (s : Finset (Test n)) (m : ℕ) {e : ℚ}
    (ht : ∀ g ∈ s, tail m (val (nor (before s g))) ≤ e) :
    avg (debt s m) ≤ (s.card : ℚ)^3 * e := by
  apply (avg_mono (fun x => (debt_spec s m x).2)).trans
  rw [avg_mul,avg_sum s (fun g x => (val (nor (before s g)) x - low m (nor (before s g)) x)^2)]
  simp_rw [low_error]
  have hh := sum_le_card_nsmul _ _ _ ht
  rw [nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (s.card : ℚ))).trans_eq (by ring)

theorem avg_abs {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ x, |f x| ≤ g x) : |avg f| ≤ avg g := by
  unfold avg
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card α : ℚ))]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x _ => h x)))
    (by positivity)

theorem gate_bound (G : Fin l → Cube n) (s : Finset (Test n)) (m : ℕ) {h : Fn n} (hw : Weight k h)
    {a b e : ℚ} (hr : |disc G (fun x => h x * remn s m x ^ 2)| ≤ a)
    (hd : |disc G (debt s m)| ≤ b) (ht : avg (debt s m) ≤ e) :
    |disc G (fun x => h x * val (nor s) x)| ≤ a+b+2*e := by
  let p := fun x => h x * val (nor s) x
  let r := fun x => h x * remn s m x ^ 2
  have hh (x) : |p x - r x| ≤ debt s m x := by
    unfold p r
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw.1 x)).trans (debt_spec s m x).1
  have h₁ := abs_le.mp (avg_abs (fun i => hh (G i)))
  have h₂ := abs_le.mp (avg_abs hh)
  rw [avg_sub] at h₁ h₂
  have h₃ := abs_le.mp hr
  have h₄ := (abs_le.mp hd).2
  change |disc G p| ≤ _
  change -a ≤ disc G r ∧ disc G r ≤ a at h₃
  unfold disc at *
  rw [abs_le]; constructor <;> linarith

#print axioms gate_bound
end Oracle.PH.Fool
