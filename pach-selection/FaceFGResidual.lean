module

public import FaceFGClip

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Filter Topology Real

variable {g : ℝ → ℝ} {x y u v : ℝ}

def PositiveChord (g : ℝ → ℝ) := ∀ ⦃x y u v⦄, 0 < g x → 0 < g y → 0 ≤ u → 0 ≤ v → u+v = 1 →
  u*g x+v*g y ≤ g (u*x+v*y)

lemma PositiveChord.convex (h : PositiveChord g) : Convex ℝ {t | 0 < g t} := by
  intro x hx y hy a b ha hb hab
  have hm := h hx hy ha hb hab
  rcases ha.eq_or_lt with he|he
  · rw [← he,zero_add] at hab
    rw [← he,hab,zero_smul,one_smul,zero_add]; exact hy
  exact (add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg hb (le_of_lt hy))).trans_le hm

lemma PositiveChord.boundary (h : PositiveChord g) (hn : ∀ t, 0 ≤ g t)
    (hx : x ∈ closure {t | 0 < g t}) (h₀ : g x = 0) (hy : 0 < g y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1) (hc : ContinuousAt g (u*x+v*y)) :
    u*g x+v*g y ≤ g (u*x+v*y) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht : ContinuousAt (fun s => g (u*s+v*y)) x := by
    have hf : ContinuousAt (fun s : ℝ => u*s+v*y) x := by fun_prop
    exact hc.tendsto.comp hf
  apply ge_of_tendsto (ht.continuousWithinAt (s := {t | 0 < g t})).tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [h₀,mul_zero,zero_add]
  exact (le_add_of_nonneg_left (mul_nonneg hu (hn t))).trans (h ht' hy hu hv he)

lemma PositiveChord.close (h : PositiveChord g) (hn : ∀ t, 0 ≤ g t)
    (hc : ContinuousOn g (Ioo 0 1)) (hs : {t | 0 < g t} ⊆ Icc (0:ℝ) 1) :
    ConcaveOn ℝ (closure {t | 0 < g t}) g := by
  refine ⟨h.convex.closure,?_⟩
  intro x hx y hy u v hu hv he
  simp only [smul_eq_mul]
  by_cases heq : x = y
  · subst y; rw [← add_mul,← add_mul,he,one_mul,one_mul]
  rcases hu.eq_or_lt with h₁|h₁
  · rw [← h₁,zero_add] at he; simp [← h₁,he]
  rcases hv.eq_or_lt with h₂|h₂
  · rw [← h₂,add_zero] at he; simp [← h₂,he]
  have hxy := closure_minimal hs isClosed_Icc
  have h₃ := hxy hx
  have h₄ := hxy hy
  have h₅ : u*x+v*y ∈ Ioo (0:ℝ) 1 := by
    rcases lt_or_gt_of_ne heq with hh|hh
    · constructor <;> linarith only [h₃.1,h₄.2,he,mul_lt_mul_of_pos_left hh h₁,
        mul_lt_mul_of_pos_left hh h₂,congrArg (· * x) he,congrArg (· * y) he]
    constructor <;> linarith only [h₄.1,h₃.2,he,mul_lt_mul_of_pos_left hh h₁,
      mul_lt_mul_of_pos_left hh h₂,congrArg (· * x) he,congrArg (· * y) he]
  have ht := hc.continuousAt (isOpen_Ioo.mem_nhds h₅)
  rcases (hn x).eq_or_lt with hz|hz <;> rcases (hn y).eq_or_lt with hw|hw
  · rw [← hz,← hw,mul_zero,mul_zero,add_zero]; exact hn _
  · exact h.boundary hn hx hz.symm hw hu hv he ht
  · rw [add_comm (u*g x),add_comm (u*x)]
    rw [add_comm (u*x)] at ht
    exact h.boundary hn hy hw.symm hz hv hu (by rw [add_comm,he]) ht
  exact h hz hw hu hv he

lemma upper_support (w : Profile) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConcaveOn ℝ (closure {t | 0 < upper w a b t}) (upper w a b) := by
  have h : PositiveChord (upper w a b) := by
    intro x y u v hx hy hu hv he
    exact upper_chord w ha hb hx hy hu hv he
  exact h.close (upper_nonneg w a b) (upper_cont w a b) (fun _ hx => (upper_pos_eq w ha hb hx).1)

end PachSelection.Orthant.NeedleSelection
