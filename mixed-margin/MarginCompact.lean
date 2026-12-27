module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MixedMargin.Compact

open Finset

variable {ι X : Type*} [Fintype ι]

/-- The least nonnegative coordinate costs after scaling. Only monotonicity
of their sum under a further diagonal map is needed, not continuity. -/
structure Profile (f : X → ι → ℝ) (p : (ι → ℝ) → ι → ℝ) (d : ℝ) : Prop where
  nonneg : ∀ w i, 0 ≤ p w i
  bound : ∀ w i x, (w i * f x i) ^ 2 ≤ p w i * ∑ j, (w j * f x j) ^ 2
  least : ∀ w i c, 0 ≤ c → (∀ x, (w i * f x i) ^ 2 ≤ c * ∑ j, (w j * f x j) ^ 2) → p w i ≤ c
  initial : ∑ i, p 1 i ≤ d
  shrink : ∀ w t : ι → ℝ, ∑ i, p (fun j => t j * w j) i ≤ ∑ i, p w i

/-- Upper payments are variables, so feasibility is closed even at rank loss. -/
def Feasible (f : X → ι → ℝ) (ε : ι → ℝ) (d : ℝ) (w l : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∀ i, 0 ≤ l i) ∧ (∑ i, l i) ≤ d ∧
  (∀ i, w i = 1 ∨ ε i ≤ l i) ∧
  ∀ i x, (w i * f x i) ^ 2 ≤ l i * ∑ j, (w j * f x j) ^ 2

private theorem closed_all {A B : Type*} [TopologicalSpace A] {P : A → B → Prop}
    (h : ∀ b, IsClosed {a | P a b}) : IsClosed {a | ∀ b, P a b} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

variable {f : X → ι → ℝ} {ε : ι → ℝ} {p : (ι → ℝ) → ι → ℝ} {d : ℝ}

theorem feasible_compact (f : X → ι → ℝ) (ε : ι → ℝ) (d : ℝ) :
    IsCompact {z : (ι → ℝ) × (ι → ℝ) | Feasible f ε d z.1 z.2} := by
  have hc : IsClosed {z : (ι → ℝ) × (ι → ℝ) | Feasible f ε d z.1 z.2} := by
    unfold Feasible
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · apply closed_all
      intro i
      rw [Set.ofPred_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)
    · apply closed_all
      intro i
      exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
    · apply closed_all
      intro i
      rw [Set.ofPred_or]
      exact (isClosed_eq (by fun_prop) continuous_const).union (isClosed_le continuous_const (by fun_prop))
    · apply closed_all
      intro i
      apply closed_all
      intro x
      exact isClosed_le (by fun_prop) (by fun_prop)
  refine (isCompact_Icc (a := (0, 0)) (b := ((1 : ι → ℝ), fun _ : ι => d))).of_isClosed_subset hc ?_
  intro z hz
  obtain ⟨hw, hl, hs, _⟩ := hz
  exact ⟨⟨fun i => (hw i).1, hl⟩, fun i => (hw i).2,
    fun i => (single_le_sum (s := univ) (f := z.2) (fun j _ => hl j) (mem_univ i)).trans hs⟩

/-- Under a coordinatewise contraction each cost retains at least the
square of its own scale factor, regardless of the other coordinates. -/
theorem Profile.retain (h : Profile f p d) (w t : ι → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1) (i : ι) :
    t i ^ 2 * p w i ≤ p (fun j => t j * w j) i := by
  let v : ι → ℝ := fun j => t j * w j
  have hi := pow_pos (ht i).1 2
  rw [mul_comm, ← le_div_iff₀ hi]
  refine h.least w i _ (div_nonneg (h.nonneg v i) hi.le) fun x => ?_
  have he : ∑ j, (v j * f x j) ^ 2 ≤ ∑ j, (w j * f x j) ^ 2 := by
    refine sum_le_sum fun j _ => ?_
    dsimp [v]
    rw [mul_assoc, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (ht j).1.le (ht j).2)
  rw [div_mul_eq_mul_div, le_div_iff₀ hi, mul_comm, ← mul_pow, ← mul_assoc]
  exact (h.bound v i x).trans (mul_le_mul_of_nonneg_left he (h.nonneg v i))

/-- Compact coordinate descent. Changed rows spend their entire caps;
unchanged rows spend only their actual costs. -/
theorem Profile.flatten (h : Profile f p d) (hε : ∀ i, 0 < ε i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∀ i, p w i ≤ ε i) ∧
      (∑ i, if w i = 1 then p w i else ε i) ≤ d := by
  classical
  have h0 : Feasible f ε d 1 (p 1) :=
    ⟨fun _ => ⟨zero_le_one, le_rfl⟩, h.nonneg 1, h.initial, fun _ => Or.inl rfl, h.bound 1⟩
  obtain ⟨⟨w,l⟩, hz, hmin⟩ := (feasible_compact f ε d).exists_isMinOn
    ⟨(1, p 1), h0⟩ (f := fun z => ∑ j, z.1 j) (by fun_prop)
  change Feasible f ε d w l at hz
  obtain ⟨hw, hl, hs, hpay, hb⟩ := hz
  have hp (j : ι) := h.least w j (l j) (hl j) (hb j)
  refine ⟨w, hw, ?_, (sum_le_sum (fun j _ => ?_)).trans hs⟩
  · intro i
    by_contra! hbad
    have hi : 0 < w i := lt_of_le_of_ne (hw i).1 fun he => by
      have hle := h.least w i 0 le_rfl (by simp [← he])
      exact (hε i).not_ge (hbad.le.trans hle)
    have hpi := (hε i).trans hbad
    let a := (1 + ε i / p w i) / 2
    have ha : 0 < a := by unfold a; have := hε i; positivity
    have ha1 : a < 1 := by
      have hd := (div_lt_one hpi).mpr hbad
      unfold a
      linarith
    have hcost : ε i ≤ a ^ 2 * p w i := by
      unfold a
      field_simp
      nlinarith only [sq_nonneg (p w i - ε i)]
    let t : ι → ℝ := fun j => if j = i then a else 1
    have ht (j : ι) : 0 < t j ∧ t j ≤ 1 := by
      unfold t
      split
      · exact ⟨ha, ha1.le⟩
      · exact ⟨zero_lt_one, le_rfl⟩
    let v := fun j => t j * w j
    let r := fun j => l j + (p v j - p w j)
    have hr (j : ι) : p v j ≤ r j := by unfold r; linarith only [hp j]
    have hf : Feasible f ε d v r := by
      refine ⟨fun j => ⟨mul_nonneg (ht j).1.le (hw j).1,
        (mul_le_of_le_one_left (hw j).1 (ht j).2).trans (hw j).2⟩,
        fun j => (h.nonneg v j).trans (hr j), ?_, ?_, fun j x =>
          (h.bound v j x).trans (mul_le_mul_of_nonneg_right (hr j) (sum_nonneg fun _ _ => sq_nonneg _))⟩
      · simp only [r, sum_add_distrib, sum_sub_distrib]
        exact (add_le_of_nonpos_right (sub_nonpos.mpr (h.shrink w t))).trans hs
      · intro j
        have hj := h.retain w t ht j
        change t j ^ 2 * p w j ≤ p v j at hj
        by_cases he : j = i
        · subst j
          simp [t] at hj
          exact Or.inr (hcost.trans (hj.trans (hr i)))
        · simp only [t, ite_eq_right he, one_pow, one_mul] at hj
          rcases hpay j with h1 | h2
          · exact Or.inl (by simp [v,t,he,h1])
          · exact Or.inr (h2.trans (le_add_of_nonneg_right (sub_nonneg.mpr hj)))
    have hmin' : ∑ j, w j ≤ ∑ j, v j := hmin (show (v,r) ∈ {z | Feasible f ε d z.1 z.2} from hf)
    apply hmin'.not_gt
    refine sum_lt_sum (fun j _ => mul_le_of_le_one_left (hw j).1 (ht j).2) ⟨i, mem_univ _, ?_⟩
    simpa [v,t] using mul_lt_of_lt_one_left hi ha1
  · split
    · exact hp j
    · exact (hpay j).resolve_left (by assumption)

end MixedMargin.Compact
