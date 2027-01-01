module

public import PlanarWalk
public import PlanarClosed

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set MeasureTheory

lemma closed_cover_cross {l r : ℝ} (hlr : l ≤ r) {L R : Set ℝ} (hL : IsClosed L) (hR : IsClosed R)
    (hl : l ∈ L) (hr : r ∈ R) (cover : Icc l r ⊆ L ∪ R) : ∃ x ∈ Icc l r, x ∈ L ∧ x ∈ R := by
  by_contra hn
  have he : Icc l r ⊆ Lᶜ ∪ Rᶜ := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inr fun h' => hn ⟨x,hx,h,h'⟩
    · exact Or.inl h
  have hl' : l ∈ Icc l r := left_mem_Icc.mpr hlr
  have hr' : r ∈ Icc l r := right_mem_Icc.mpr hlr
  obtain ⟨x,hx,hx₁,hx₂⟩ := isPreconnected_Icc Lᶜ Rᶜ hL.isOpen_compl hR.isOpen_compl he
    ⟨r,hr',fun h => hn ⟨r,hr',h,hr⟩⟩ ⟨l,hl',fun h => hn ⟨l,hl',hl,h⟩⟩
  exact (cover hx).elim hx₁ hx₂

variable {μ ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- No atom-free assumption is needed in this step. Mass on a cut ray
may count for both closed subintervals. -/
theorem split_third (μ : Measure Plane) [IsProbabilityMeasure μ] {p : Plane} {a b : ℝ}
    (hab : a ≤ b) (hm : 1/3 ≤ μ.real (sector p a b)) : ∃ t, Split μ p a t b := by
  let L := {t : ℝ | 1/6 ≤ μ.real (sector p t b)}
  let R := {t : ℝ | 1/6 ≤ μ.real (sector p a t)}
  have hL : IsClosed L := closed_quota μ (E := fun t => sector p t b)
    (closed_sector continuous_const continuous_snd continuous_fst continuous_const) (by norm_num)
  have hR : IsClosed R := closed_quota μ (E := fun t => sector p a t)
    (closed_sector continuous_const continuous_snd continuous_const continuous_fst) (by norm_num)
  have hu : Icc a b ⊆ L ∪ R := by
    intro t ht
    have h := hm
    rw [sector_split p ht.1 ht.2] at h
    have hs := h.trans (measureReal_union_le _ _)
    change 1/6 ≤ μ.real (sector p t b) ∨ 1/6 ≤ μ.real (sector p a t)
    by_contra! hn
    linarith only [hs,hn.1,hn.2]
  have hh : 1/6 ≤ μ.real (sector p a b) := by linarith only [hm]
  obtain ⟨t,ht,hl,hr⟩ := closed_cover_cross hab hL hR hh hh hu
  exact ⟨t,ht,hr,hl⟩

/-- Labels are fixed before the third law. Exactly the forward labels are
retained; their widths are `d-a`, `b-d`, and `a+π-b` in the indicated order
up to the first-two-color swap. -/
def MenuAt (μ ν : Measure Plane) (p : Plane) :=
  ∃ (a d b : Fin 6 → ℝ) (swap : Fin 6 → Bool),
    (∀ j, b j ≤ a j+π → a j ≤ d j ∧ d j ≤ b j ∧
      1/6 ≤ μ.real (first p (a j) (d j) (b j) (swap j)) ∧
      1/6 ≤ ν.real (first p (a j) (d j) (b j) (!(swap j)))) ∧
    ∀ x : Plane, ∃ j, b j ≤ a j+π ∧ x ∈ sector p (b j) (a j+π)

variable {p : Plane} {θ : ℤ → ℝ}

lemma Thirds.splits (h : Thirds μ ν p θ) :
    ∃ α β : ℤ → ℝ, (∀ i, β (i+3) = β i+2*π) ∧
      (∀ i, Split μ p (θ i) (α i) (θ (i+1))) ∧
      (∀ i, Split ν p (θ i+π) (β i+π) (θ (i+1)+π)) := by
  choose α hα using fun i => split_third μ (h.ordered i) (h.left i)
  obtain ⟨β,hβ,hβ'⟩ := periodic_splits (μ := ν) (p := p) h.period π (fun i =>
    split_third ν (by linarith only [h.ordered i]) (h.right i))
  exact ⟨α,β,hβ,hα,hβ'⟩

theorem Thirds.menu (h : Thirds μ ν p θ) : MenuAt μ ν p := by
  obtain ⟨α,β,hp,hα,hβ⟩ := h.splits
  refine ⟨nextStart α β 0,walkCut θ 0,fun j => endpoint α β 0 j.val,walkSwap,
    fun j _ => walk_row hα hβ 0 j,?_⟩
  intro x
  have hmem : x ∈ ⋃ j, menuLast p α β 0 j := by
    rw [menu_cover p α β hp 0 (polar_cover p _)]
    exact mem_univ x
  obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
  refine ⟨j,?_⟩
  rw [nextStart,sub_add_cancel]
  refine ⟨?_,hj⟩
  obtain ⟨u,hu,_⟩ := hj
  exact hu.1.trans hu.2

/-- `menu_select` with the polar representation and all six mass inputs
proved from the trisection data, including reflex thirds. -/
theorem Thirds.select (h : Thirds μ ν p θ) (τ : Measure Plane) [IsProbabilityMeasure τ] :
    ∃ A B C : Set Plane, 1/6 ≤ μ.real A ∧ 1/6 ≤ ν.real B ∧ 1/6 ≤ τ.real C ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, p ∈ convexHull ℝ ({x,y,z} : Set Plane) := by
  obtain ⟨α,β,hp,hα,hβ⟩ := h.splits
  exact menu_select p α β hp 0 (walkCut θ 0) walkSwap μ ν (polar_cover p _)
    (fun j _ => (walk_row hα hβ 0 j).2.2) τ

end PachSelection.OppositeThirds
