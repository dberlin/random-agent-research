module

public import LawUpper

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {w b : I → ℝ} {ε : ℝ}

def costs (conv : Convention) (w b : I → ℝ) (ε : ℝ) : Set ℝ :=
  {d | 0 ≤ d ∧ ∃ f : Cube I → ℝ, Feasible conv w d f ∧ unifAvg (fun x => |f x-prodDensity b x|) ≤ ε}

/-- A feasible real cutoff can always be rounded down to an actual
    subset cost, including zero via the empty subset. -/
lemma round_down (hw : ∀ i, 0 < w i) {conv : Convention} {d : ℝ}
    (h : d ∈ costs conv w b ε) :
    ∃ J : Finset I, (∑ i ∈ J, w i) ∈ costs conv w b ε ∧ (∑ i ∈ J, w i) ≤ d := by
  obtain ⟨hd,f,hf,he⟩ := h
  let s := univ.filter fun J : Finset I => (∑ i ∈ J, w i) ≤ d
  have h₀ : ∅ ∈ s := mem_filter.mpr ⟨mem_univ _,by rw [sum_empty]; exact hd⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image s (fun K => ∑ i ∈ K, w i) ⟨_,h₀⟩
  refine ⟨J,⟨sum_nonneg (fun i _ => (hw i).le),f,⟨?_,hf.2⟩,he⟩,(mem_filter.mp hJ).2⟩
  intro K hk
  apply hf.1 K
  exact lt_of_not_ge fun le => hk.not_ge (hmax K (mem_filter.mpr ⟨mem_univ _,le⟩))

theorem least_cost (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (he : 0 < ε) (he' : ε < 1) (conv : Convention) :
    ∃ d : ℝ, IsLeast (costs conv w b ε) d ∧
      d ≤ totalS w b + Real.sqrt (4/ε^2-1) * totalT w b := by
  obtain ⟨f,fit,low⟩ := witness hw hb he he'
  have h : budget w b ε ∈ costs conv w b ε := ⟨budget_nonnegative hw b ε,f,fit conv,low⟩
  obtain ⟨J,hJ,_⟩ := round_down hw h
  let s := univ.filter fun K : Finset I => (∑ i ∈ K, w i) ∈ costs conv w b ε
  have ne : s.Nonempty := ⟨J,mem_filter.mpr ⟨mem_univ _,hJ⟩⟩
  obtain ⟨K,hK,bot⟩ := exists_min_image s (fun L => ∑ i ∈ L, w i) ne
  have least : IsLeast (costs conv w b ε) (∑ i ∈ K, w i) := by
    refine ⟨(mem_filter.mp hK).2,fun d hd => ?_⟩
    obtain ⟨L,hL,le⟩ := round_down hw hd
    exact (bot L (mem_filter.mpr ⟨mem_univ _,hL⟩)).trans le
  exact ⟨_,least,least.2 h⟩

end PartialComposition.ProductLaw.Finite
