module

public import MoveWeight
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace Move
open JumpCharge MeasureTheory
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Config (X : I → Type*) := ∀ i, X i

def choose (b : Config X × Config X) (z : Cube I) : Config X :=
  fun i => if z i then b.2 i else b.1 i

def exchange (z : Cube I) (b : Config X × Config X) : Config X × Config X :=
  (choose b z, choose b (fun i => !z i))

def replace (x y : Config X) (H : Finset I) : Config X := fun i => if i ∈ H then y i else x i

omit [Fintype I] in
theorem switch (z : Cube I) (b : Config X × Config X) (H : Finset I) :
    replace (exchange z b).1 (exchange z b).2 H = choose b (overwrite z H (fun i => !z i)) := by
  funext i; by_cases hi : i ∈ H <;> simp [replace,exchange,choose,overwrite,hi]

theorem selector_poly {P : Config X → E} {d : ℕ} (hp : RationalWalsh.Degree d P)
    (b : Config X × Config X) : Poly Finset.univ d (fun z => P (choose b z)) := by
  let f := fun z => P (choose b z)
  have hf : RationalWalsh.Degree d f := hp.comp (Y := fun _ => Bool) (fun i v => if v then b.2 i else b.1 i)
  have h (S : Finset I) : Poly Finset.univ d (fun z => walsh S z • RationalWalsh.coeff f S) := by
    by_cases hs : S.card ≤ d
    · exact .term S (Finset.subset_univ _) hs _
    simp only [hf.vanish (not_le.mp hs),smul_zero]; exact .const _ _ _
  have hh (T : Finset (Finset I)) : Poly Finset.univ d
      (fun z => ∑ S ∈ T, walsh S z • RationalWalsh.coeff f S) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const _ _ _
    | insert i T hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
  simpa only [RationalWalsh.inversion] using hh Finset.univ

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

open Set Measure

omit [DecidableEq I] in
/-- Swapping any prescribed coordinates of two independent product samples
leaves their full joint distribution unchanged. -/
theorem preserves (z : Cube I) : MeasurePreserving (exchange (X := X) z)
    ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have h (w : Cube I) : Measurable (fun b : Config X × Config X => choose b w) := by
    apply measurable_pi_iff.mpr
    intro i
    cases hi : w i
    · simpa only [choose,hi,Bool.false_eq_true,ite_false,Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_fst (α := Config X) (β := Config X))
    · simpa only [choose,hi,ite_true,Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_snd (α := Config X) (β := Config X))
  have hm : Measurable (exchange (X := X) z) := (h z).prodMk (h _)
  refine ⟨hm,?_⟩
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn))) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨s, ⟨s, hs, rfl⟩, ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩
    have he : exchange z ⁻¹' (univ.pi s ×ˢ univ.pi t) =
        univ.pi (fun i => if z i then t i else s i) ×ˢ univ.pi (fun i => if z i then s i else t i) := by
      ext b
      simp only [mem_preimage,mem_prod,exchange,choose,mem_pi,mem_univ,forall_const,
        ← forall_and]
      exact forall_congr' fun i => by by_cases hi : z i = true <;> simp [hi,and_comm]
    have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (mem_univ _)
    have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ _)
    rw [Measure.map_apply hm ((MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht')), he]
    simp only [Measure.prod_prod, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : z i = true <;> simp [hi,mul_comm]

theorem averaged {g : Config X × Config X → ℝ}
    (hg : Integrable g ((Measure.pi μ).prod (Measure.pi μ))) :
    (∫ b, (𝔼 z, g (exchange z b)) ∂(Measure.pi μ).prod (Measure.pi μ)) =
      ∫ b, g b ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have h (z : Cube I) : (∫ b, g (exchange z b) ∂(Measure.pi μ).prod (Measure.pi μ)) =
      ∫ b, g b ∂(Measure.pi μ).prod (Measure.pi μ) := by
    rw [← integral_map (preserves μ z).measurable.aemeasurable
      (by rw [(preserves μ z).map_eq]; exact hg.aestronglyMeasurable), (preserves μ z).map_eq]
  simp only [Finset.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum Finset.univ (f := fun z b => g (exchange z b))
    (fun z _ => (preserves μ z).integrable_comp_of_integrable hg)]
  simp only [h,← Finset.expect_eq_sum_div_card, Finset.expect_const Finset.univ_nonempty]

theorem average_bound {w : Config X → ℝ} {B : ℝ}
    (hw : Integrable w (Measure.pi μ)) (hw0 : ∀ x, 0 ≤ w x) (hb : 0 ≤ B)
    {g : Config X × Config X → ℝ}
    (h : ∀ b, (𝔼 z, g (exchange z b)) ≤ B * (𝔼 z, w (choose b z))) :
    (∫ b, g b ∂(Measure.pi μ).prod (Measure.pi μ)) ≤ B * (∫ x, w x ∂Measure.pi μ) := by
  by_cases hg : Integrable g ((Measure.pi μ).prod (Measure.pi μ))
  · have hh : Integrable (fun b : Config X × Config X => w b.1) ((Measure.pi μ).prod (Measure.pi μ)) :=
      measurePreserving_fst.integrable_comp_of_integrable hw
    have hi {j : Config X × Config X → ℝ} (hj : Integrable j ((Measure.pi μ).prod (Measure.pi μ))) :
        Integrable (fun b => 𝔼 z, j (exchange z b)) ((Measure.pi μ).prod (Measure.pi μ)) := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (integrable_finsetSum _ fun z _ => (preserves μ z).integrable_comp_of_integrable hj).div_const _
    have he := integral_mono (hi hg) ((hi hh).const_mul B) h
    rw [averaged μ hg,integral_const_mul,averaged μ hh,integral_fun_fst] at he
    simpa using he
  · rw [integral_undef hg]; exact mul_nonneg hb (integral_nonneg hw0)

end Move
#print axioms Move.preserves
#print axioms Move.average_bound
