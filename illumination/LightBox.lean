module

public import LightRounding
public import LightTies

@[expose] public section
namespace Illumination
open Finset

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- A box plus finitely many extra supporting half-spaces centered at `p`.
A strip is represented by including both orientations of its row. -/
def InCutBox (a : ι → Fin d → ℝ) (p x : Fin d → ℝ) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ ∀ r, centeredEval (a r) p x ≤ 1

/-- No three distinct extra rows are tight at a feasible point. -/
def SparseCuts (a : ι → Fin d → ℝ) (p : Fin d → ℝ) : Prop :=
  ∀ x, InCutBox a p x → ∀ r s, r ≠ s → centeredEval (a r) p x = 1 →
    centeredEval (a s) p x = 1 → ∀ t, centeredEval (a t) p x = 1 → t = r ∨ t = s

private theorem mix_eval (c p x y : Fin d → ℝ) (t : ℝ) :
    centeredEval c p (fun i => (1-t)*x i+t*y i) =
      (1-t)*centeredEval c p x+t*centeredEval c p y := by
  unfold centeredEval
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- A segment staying on the two active hyperplanes cannot exit through a
third cut. The box endpoint need not have been chosen from the cut body. -/
theorem two_active_feasible {a : ι → Fin d → ℝ} {p x y : Fin d → ℝ}
    (hs : SparseCuts a p) (hx : InCutBox a p x) (hy : ∀ i, |y i| ≤ 1)
    {r s : ι} (hrs : r ≠ s) (hr : centeredEval (a r) p x = 1)
    (hs' : centeredEval (a s) p x = 1) (hr' : centeredEval (a r) p y = 1)
    (ht' : centeredEval (a s) p y = 1) : InCutBox a p y := by
  classical
  refine ⟨hy, fun q => ?_⟩
  by_contra! hq
  let V := univ.filter fun t => 1 < centeredEval (a t) p y
  have hm (t) (h : t ∈ V) : 1 < centeredEval (a t) p y := (mem_filter.mp h).2
  have hl (t) (h : t ∈ V) : centeredEval (a t) p x < 1 := by
    refine (hx.2 t).lt_of_ne fun he => ?_
    rcases hs x hx r s hrs hr hs' t he with rfl | rfl <;> linarith [hm _ h]
  let f := fun t => (1-centeredEval (a t) p x) /
    (centeredEval (a t) p y-centeredEval (a t) p x)
  obtain ⟨u, hu, hmin⟩ := exists_min_image V f ⟨q, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
  have hden (t) (h : t ∈ V) := sub_pos.mpr ((hl t h).trans (hm t h))
  have h0 : 0 ≤ f u := (div_pos (sub_pos.mpr (hl u hu)) (hden u hu)).le
  have h1 : f u ≤ 1 := (div_le_iff₀ (hden u hu)).2 (by linarith [hm u hu])
  let z := fun i => (1-f u)*x i+f u*y i
  have hz : InCutBox a p z := by
    constructor
    · intro i
      apply abs_le.mpr
      obtain ⟨hx₁,hx₂⟩ := abs_le.mp (hx.1 i)
      obtain ⟨hy₁,hy₂⟩ := abs_le.mp (hy i)
      dsimp [z]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx₁ (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left hx₂ (sub_nonneg.mpr h1)]
    · intro t
      unfold z
      rw [mix_eval]
      by_cases h : t ∈ V
      · have hh := (le_div_iff₀ (hden t h)).mp (hmin t h)
        linarith only [hh]
      · have ht : centeredEval (a t) p y ≤ 1 := le_of_not_gt fun h' =>
          h (mem_filter.mpr ⟨mem_univ _, h'⟩)
        nlinarith [mul_le_mul_of_nonneg_left (hx.2 t) (sub_nonneg.mpr h1)]
  have he : centeredEval (a u) p z = 1 := by
    unfold z
    rw [mix_eval]
    have hh : f u * (centeredEval (a u) p y-centeredEval (a u) p x) =
        1-centeredEval (a u) p x := div_mul_cancel₀ _ (hden u hu).ne'
    linarith only [hh]
  have hit (t) (ha : centeredEval (a t) p x = 1) (hb : centeredEval (a t) p y = 1) :
      centeredEval (a t) p z = 1 := by unfold z; rw [mix_eval, ha, hb]; ring
  rcases hs z hz r s hrs (hit r hr hr') (hit s hs' ht') u he with rfl | rfl <;>
    linarith [hm _ hu]

private theorem row_eval (a p x : Fin d → ℝ) :
    affineRow a (∑ i, a i * p i) x = centeredEval a p x := by
  simp only [centeredEval, affineRow, mul_sub, sum_sub_distrib]

private theorem midpoint_eval (a p σ : Fin d → ℝ) (i : Fin d) :
    centeredEval a p (Function.update σ i 0) = centeredEval a p σ - a i * σ i := by
  rw [← row_eval, affineRow_update, row_eval]
  ring

private def Requests (a : ι → Fin d → ℝ) (p σ : Fin d → ℝ) (i : Fin d) : Prop :=
  σ i ≠ p i ∧ ∀ r, centeredEval (a r) p σ - a r i * σ i ≤ 1

private def Repairs (a : ι → Fin d → ℝ) (p σ v : Fin d → ℝ) : Prop :=
  (∀ i, 0 < σ i * v i) ∧
    (∀ r, 0 < centeredEval (a r) p σ → 0 < ∑ i, a r i * v i) ∧
    ∀ b, centeredEval (a b) p σ = 0 →
      (∃ i, Requests a p σ i ∧ ∃ r, centeredEval (a r) p σ = 2 ∧
        a r i * σ i = 1 ∧ a b i * σ i = -1) → 0 < ∑ i, a b i * v i

private theorem hit_pair {a : ι → Fin d → ℝ} {p x : Fin d → ℝ}
    (ha : ∀ r i, |a r i| ≤ 1) (hs : SparseCuts a p) (hx : InCutBox a p x)
    (v : (Fin d → ℝ) → Fin d → ℝ) (hv : ∀ σ, (∀ i, |σ i| = 1) → Repairs a p σ (v σ))
    (r s : ι) (hr : centeredEval (a r) p x = 1) (ht : centeredEval (a s) p x = 1) :
    ∃ σ, CornerOnFace x σ ∧ 0 < ∑ i, a r i * v σ i ∧ 0 < ∑ i, a s i * v σ i := by
  have h := two_row_rounding (a r) (a s) (∑ i, a r i * p i) (∑ i, a s i * p i)
    x (ha r) (ha s) hx.1 (by rw [row_eval, hr]) (by rw [row_eval, ht])
  simp only [row_eval] at h
  rcases h with ⟨σ, hσ, hrσ, htσ⟩ | ⟨_, _, i, σ, τ, _, hσ, hτ, hi, he, h1, h2, h3, h4, h5, h6⟩
  · exact ⟨σ, hσ, (hv σ hσ.1).2.1 r hrσ, (hv σ hσ.1).2.1 s htσ⟩
  have hrs : r ≠ s := fun e => by subst s; linarith only [h5, h6]
  have hy : ∀ j, |Function.update σ i (0 : ℝ) j| ≤ 1 := by
    intro j
    by_cases ej : j = i
    · simp [ej]
    · rw [Function.update_of_ne ej, hσ.1]
  have hmid := two_active_feasible hs hx hy hrs hr ht
    (by rw [midpoint_eval, h1, h5]; norm_num) (by rw [midpoint_eval, h2, h6]; norm_num)
  have hm (t) := hmid.2 t
  by_cases hne : σ i ≠ p i
  · have hreq : Requests a p σ i := ⟨hne, fun t => by rw [← midpoint_eval]; exact hm t⟩
    exact ⟨σ, hσ, (hv σ hσ.1).2.1 r (by rw [h1]; norm_num),
      (hv σ hσ.1).2.2 s h2 ⟨i,hreq,r,h1,h5,h6⟩⟩
  have hne' : τ i ≠ p i := by
    intro e
    have hh : σ i = 0 := by linarith only [hi, e, not_not.mp hne]
    simpa [hh] using hσ.1 i
  have eq : Function.update τ i (0 : ℝ) = Function.update σ i 0 := by
    funext j
    by_cases eji : j = i
    · simp [eji]
    · simp [eji, he j eji]
  have hreq : Requests a p τ i := ⟨hne', fun t => by rw [← midpoint_eval, eq]; exact hm t⟩
  exact ⟨τ, hτ, (hv τ hτ.1).2.2 r h3 ⟨i,hreq,s,h4,by rw [hi,mul_neg,h6]; norm_num,
    by rw [hi,mul_neg,h5]⟩, (hv τ hτ.1).2.1 s (by rw [h4]; norm_num)⟩

/-- One common family of at most `2^d` directions passes every active-row
strict test. The assignment of a direction is independent of the point. -/
theorem sparse_box_directions (a : ι → Fin d → ℝ) (p : Fin d → ℝ)
    (ha : ∀ r i, |a r i| ≤ 1) (hp : ∀ i, |p i| ≤ 1)
    (hminor : ∀ r s i j, i ≠ j → |a r i * a s j - a r j * a s i| ≤ 1)
    (hs : SparseCuts a p) :
    ∃ V : (Fin d → Bool) → Fin d → ℝ, ∀ x, InCutBox a p x → ∃ b,
      (∀ i, |x i| = 1 → 0 < x i * V b i) ∧
      ∀ r, centeredEval (a r) p x = 1 → 0 < ∑ i, a r i * V b i := by
  classical
  have hex (σ : Fin d → ℝ) : ∃ v, (∀ i, |σ i| = 1) → Repairs a p σ v := by
    by_cases hσ : ∀ i, |σ i| = 1
    · let J := univ.filter (Requests a p σ)
      have hj (i) (hi : i ∈ J) := (mem_filter.mp hi).2
      obtain ⟨v,hv,hpos,hfix⟩ := simultaneous_tie_repair a p σ J ha hminor hσ hp
        (fun i hi => (hj i hi).1) (fun i hi => (hj i hi).2)
      refine ⟨v, fun _ => ⟨hv,hpos,fun b hb h => hfix b hb ?_⟩⟩
      obtain ⟨i,hi,hr⟩ := h
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hr⟩
    · exact ⟨0, fun h => (hσ h).elim⟩
  choose v hv using hex
  let corner := fun (b : Fin d → Bool) (i : Fin d) => if b i then (1 : ℝ) else -1
  refine ⟨fun b => v (corner b), fun x hx => ?_⟩
  suffices ∃ σ, CornerOnFace x σ ∧ ∀ r, centeredEval (a r) p x = 1 →
      0 < ∑ i, a r i * v σ i by
    obtain ⟨σ, hσ, ht⟩ := this
    let b := fun i => decide (σ i = 1)
    have he : corner b = σ := by
      funext i
      rcases eq_or_eq_neg_of_abs_eq (hσ.1 i) with h | h <;> norm_num [corner,b,h]
    refine ⟨b, ?_⟩
    dsimp only
    rw [he]
    exact ⟨fun i hi => by rw [← hσ.2 i hi]; exact (hv σ hσ.1).1 i, ht⟩
  by_cases hit : ∃ r, centeredEval (a r) p x = 1
  · obtain ⟨r, hr⟩ := hit
    by_cases other : ∃ s, r ≠ s ∧ centeredEval (a s) p x = 1
    · obtain ⟨s, hrs, ht⟩ := other
      obtain ⟨σ, hσ, h1, h2⟩ := hit_pair ha hs hx v hv r s hr ht
      refine ⟨σ, hσ, fun t et => ?_⟩
      rcases hs x hx r s hrs hr ht t et with rfl | rfl <;> assumption
    obtain ⟨σ,hσ,h1,_⟩ := hit_pair ha hs hx v hv r r hr hr
    refine ⟨σ, hσ, fun t et => ?_⟩
    have e : r = t := Classical.byContradiction fun ne => other ⟨t,ne,et⟩
    exact e ▸ h1
  let σ := fun i => if x i = 1 then (1 : ℝ) else -1
  refine ⟨σ, ⟨fun i => ?_, fun i hi => ?_⟩, fun r hr => (hit ⟨r,hr⟩).elim⟩
  · unfold σ; split <;> simp
  · rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> norm_num [σ,h]

open Filter Topology

private theorem strict_step {a b : ℝ} (ha : a ≤ 1) (hb : a = 1 → 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a - t * b < 1 := by
  rcases ha.eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (sub_lt_self _ (mul_pos (show 0 < t from ht) (hb h))).trans_eq h
  have hf : Continuous (fun t : ℝ => a - t * b) := by fun_prop
  exact (hf.continuousAt.eventually_lt continuousAt_const (by simpa using h : a - 0*b < 1)).filter_mono
    nhdsWithin_le_nhds

/-- Strict illumination of the entire normalized body, not just its vertices.
The Boolean sign vectors index at most `2^d` directions; a point may choose
its own step length. No interior condition is imposed on the center `p`. -/
theorem sparse_box_illumination (a : ι → Fin d → ℝ) (p : Fin d → ℝ)
    (ha : ∀ r i, |a r i| ≤ 1) (hp : ∀ i, |p i| ≤ 1)
    (hminor : ∀ r s i j, i ≠ j → |a r i * a s j - a r j * a s i| ≤ 1)
    (hs : SparseCuts a p) :
    ∃ V : (Fin d → Bool) → Fin d → ℝ, ∀ x, InCutBox a p x → ∃ b, ∃ t : ℝ, 0 < t ∧
      x - t • V b ∈ interior {y | InCutBox a p y} := by
  obtain ⟨V,hV⟩ := sparse_box_directions a p ha hp hminor hs
  refine ⟨V, fun x hx => ?_⟩
  obtain ⟨b,hb,hr⟩ := hV x hx
  have box : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, |x i - t * V b i| < 1 := by
    refine eventually_all.mpr fun i => ?_
    have hh := abs_le.mp (hx.1 i)
    have hp' : x i = 1 → 0 < V b i := fun he => by
      simpa [he] using hb i (by simp [he])
    have hn' : -x i = 1 → 0 < -V b i := fun he => by
      have he' : x i = -1 := by linarith
      simpa [he'] using hb i (by simp [he'])
    filter_upwards [strict_step hh.2 hp', strict_step (by linarith : -x i ≤ 1) hn']
      with t h1 h2
    exact abs_lt.mpr ⟨by linarith, h1⟩
  have cuts : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r, centeredEval (a r) p x -
      t * (∑ i, a r i * V b i) < 1 := eventually_all.mpr fun r => strict_step (hx.2 r) (hr r)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hbox, hcuts⟩ := (hpos.and (box.and cuts)).exists
  refine ⟨b,t,ht,mem_interior_iff_mem_nhds.mpr ?_⟩
  have h₁ : ∀ᶠ y in 𝓝 (x - t • V b), ∀ i, |y i| < 1 := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_apply i).abs.continuousAt.eventually_lt continuousAt_const (hbox i)
  have h₂ : ∀ᶠ y in 𝓝 (x - t • V b), ∀ r, centeredEval (a r) p y < 1 := by
    refine eventually_all.mpr fun r => ?_
    have hf : Continuous (centeredEval (a r) p) := by unfold centeredEval; fun_prop
    apply hf.continuousAt.eventually_lt continuousAt_const
    convert hcuts r using 2
    unfold centeredEval
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact (h₁.and h₂).mono fun _ hy => ⟨fun i => (hy.1 i).le, fun r => (hy.2 r).le⟩

end Illumination
