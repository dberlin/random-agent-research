module

public import Patterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F : Type} [Field F]

/-- Keep the factors away from `s` fixed and solve for the remaining factors row by row. -/
private theorem fillRows [Fintype I] {T U : Table I V F} {s : I} {u : V} {l t : ℕ}
    (comp : Complete T s u t) (len : l ≤ t) {p : Fin l → Pattern I}
    (agree : ∀ v, v ≠ u → rows s T v = rows s U v) (h : Realizes U p) : Realizes T p := by
  obtain ⟨f, dep, eq⟩ := h
  choose B hb using fun j => ((p j).unique s).exists
  let g (j : Fin l) (x : I → V) := ∏ C ∈ (p j).parts.erase (B j), f j C x
  have gd (j : Fin l) : On (Finset.univ.erase s \ (B j).erase s) (g j) := by
    intro x y e
    apply Finset.prod_congr rfl
    intro C hc
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hc
    apply dep j C mem
    intro i hi
    have out : i ∉ B j := fun hi' => ne (((p j).unique i).unique ⟨mem, hi⟩ ⟨(hb j).1, hi'⟩)
    exact e i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨by rintro rfl; exact out (hb j).2, Finset.mem_univ _⟩,
      fun h' => out (Finset.mem_erase.mp h').2⟩)
  let G : System (Finset.univ.erase s) V F l :=
    ⟨fun j => (B j).erase s, fun j => Finset.erase_subset_erase s (Finset.subset_univ _), g, gd⟩
  have off (v : V) (hv : v ≠ u) : rows s T v ∈ G.space := by
    rw [agree v hv]
    refine (G.mem _).mpr ⟨fun j => rows s (f j (B j)) v,
      fun j => (dep j _ (hb j).1).row s v, ?_⟩
    funext x
    change U (Function.update x s v) = _
    rw [eq, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.prod_erase_mul _ _ (hb j).1]
    exact congrArg (· * f j (B j) (Function.update x s v))
      (congrFun ((gd j).fixed (s := s) (by simp) v) x)
  have allRows (v : V) : rows s T v ∈ G.space := by
    by_cases hv : v = u
    · subst v; exact comp len G off
    · exact off v hv
  choose a ha rep using fun v => (G.mem _).mp (allRows v)
  let F' (j : Fin l) (C : Finset I) (x : I → V) := if C = B j then a (x s) j x else f j C x
  refine ⟨F', ?_, ?_⟩
  · intro j C hc x y e
    by_cases he : C = B j
    · subst C
      simp only [F', ite_true, e s (hb j).2]
      exact ha _ j x y fun i hi => e i (Finset.mem_erase.mp hi).2
    · simp only [F', ite_eq_right he, dep j C hc x y e]
  · intro x
    have hx := congrFun (rep (x s)) x
    change T (Function.update x s (x s)) = _ at hx
    rw [Function.update_eq_self, Finset.sum_apply] at hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.prod_erase_mul _ _ (hb j).1]
    change g j x * a (x s) j x = _
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (by simp [F'])
    intro C hc
    simp [F', (Finset.mem_erase.mp hc).1]

/-- Completing one missing row preserves any prescribed list of at most `t` partitions. -/
theorem restore [Fintype I] {T : Table I V F} {s : I} {u : V} {l t : ℕ}
    (comp : Complete T s u t) (len : l ≤ t) (p : Fin l → Pattern I) :
    Realizes T p ↔ Realizes (dropRow T s u) p := by
  have agree (v : V) (hv : v ≠ u) : rows s (dropRow T s u) v = rows s T v := by
    funext x
    simp [rows, dropRow, hv]
  have zero : Complete (dropRow T s u) s u t := by
    intro _ _ G _
    have h : rows s (dropRow T s u) u = 0 := by
      funext x
      simp [rows, dropRow]
    rw [h]
    exact G.space.zero_mem
  exact ⟨fillRows zero len agree, fillRows comp len fun v hv => (agree v hv).symm⟩

#print axioms restore
end SliceCore.Block
