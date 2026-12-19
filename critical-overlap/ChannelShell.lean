module
public import MaskChannel

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped Classical symmDiff

variable {X Y U V : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace V]

/-- Only the first joint law is needed to price the boundary layer. -/
lemma shell_error {μ : Measure X} {ν : Measure Y} {ρ : Measure U} {τ : Measure V}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    {f : X → U} {g : Y → V} (hf : MeasurePreserving f μ ρ) (hg : MeasurePreserving g ν τ)
    {E F : Set (X × Y)} {S T : Set (U × V)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hst : S ⊆ T) (A : Set X) (B : Set Y)
    (h : ∀ x ∉ A, ∀ y ∉ B, (x,y) ∈ E ∆ F → (f x,g y) ∈ T \ S) :
    (μ.prod ν).real (E ∆ F) ≤ (ρ.prod τ).real T - (ρ.prod τ).real S + (μ.real A + ν.real B) := by
  have hm := hf.prod hg
  have sub : E ∆ F ⊆ Prod.map f g ⁻¹' (T \ S) ∪ (A ×ˢ univ ∪ univ ×ˢ B) := by
    rintro ⟨x,y⟩ hp
    by_cases ha : x ∈ A
    · exact Or.inr (Or.inl ⟨ha,mem_univ _⟩)
    by_cases hb : y ∈ B
    · exact Or.inr (Or.inr ⟨mem_univ _,hb⟩)
    exact Or.inl (h x ha y hb hp)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  have hdiff : (μ.prod ν).real (Prod.map f g ⁻¹' (T \ S)) =
      (ρ.prod τ).real T - (ρ.prod τ).real S := by
    rw [← measureReal_sdiff hst hs,Measure.real,Measure.real,← hm.map_eq,
      Measure.map_apply hm.measurable (ht.diff hs)]
  rw [hdiff]
  apply add_le_add le_rfl
  apply (measureReal_union_le _ _).trans_eq
  simp [Measure.real,Measure.prod_prod]

/-- Off the two separate exceptional sets the weighted prefix discrepancy
is at most the sum of the two errors, including at the empty prefix. -/
lemma grid_shell {n : ℕ} {a b h r t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : (Fin n → ℝ) × (Fin n → ℝ))
    (hx : ∀ j : Fin (n+1), |prefixSum n j.val x.1 - prefixSum n j.val x.2| ≤ r)
    (hy : ∀ j : Fin (n+1), |prefixSum n j.val y.1 - prefixSum n j.val y.2| ≤ t)
    (he : (x,y) ∈ (Prod.map Prod.fst Prod.fst ⁻¹' jointGrid n a b h) ∆
      (Prod.map Prod.snd Prod.snd ⁻¹' jointGrid n a b h)) :
    (x.1,y.1) ∈ jointGrid n a b (h + (a*r+b*t)) \ jointGrid n a b (h - (a*r+b*t)) := by
  have hd (j : Fin (n+1)) :
      |a * prefixSum n j.val x.1 + b * prefixSum n j.val y.1 -
        (a * prefixSum n j.val x.2 + b * prefixSum n j.val y.2)| ≤ a*r+b*t := by
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx j) ha.le) (mul_le_mul_of_nonneg_left (hy j) hb.le)
  have hp := (abs_nonneg _).trans (hd 0)
  rcases he with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
  · change (x.1,y.1) ∈ jointGrid n a b h at h₁
    change (x.2,y.2) ∉ jointGrid n a b h at h₂
    refine ⟨fun j => (h₁ j).trans (le_add_of_nonneg_right hp),fun hl => h₂ fun j => ?_⟩
    simpa only [Prod.fst,Prod.snd] using (show a * prefixSum n j.val x.2 + b * prefixSum n j.val y.2 ≤ h by
      have hj := hl j
      dsimp only at hj
      linarith only [hj,(abs_le.mp (hd j)).1])
  · change (x.2,y.2) ∈ jointGrid n a b h at h₂
    change (x.1,y.1) ∉ jointGrid n a b h at h₁
    refine ⟨fun j => ?_,fun hl => h₁ fun j => (hl j).trans (sub_le_self h hp)⟩
    have hj := h₂ j
    dsimp only at hj ⊢
    linarith only [hj,(abs_le.mp (hd j)).2]

end
end CriticalOverlap
