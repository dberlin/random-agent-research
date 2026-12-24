module

public import AllPatterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F : Type} [Field F]

/-- An essential singleton factor gives a nonzero class modulo one system common to every row. -/
theorem singleton_witness [Fintype I] {l t : ℕ} {p : Fin l → Pattern I}
    {U H : Table I V F} {f : V → F} {s : I} (len : l ≤ t)
    (dep : On (Finset.univ.erase s) H)
    (other : Realizes (fun x => U x - f (x s) * H x) p) (essential : ¬ Realizes U p) :
    ∃ G : System (Finset.univ.erase s) V F t, H ∉ G.space ∧
      ∀ v, rows s U v - f v • H ∈ G.space := by
  obtain ⟨a, ha, eq⟩ := other
  choose B hb using fun j => ((p j).unique s).exists
  let g (j : Fin l) (x : I → V) := ∏ C ∈ (p j).parts.erase (B j), a j C x
  have gd (j : Fin l) : On (Finset.univ.erase s \ (B j).erase s) (g j) := by
    intro x y e
    apply Finset.prod_congr rfl
    intro C hc
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hc
    apply ha j C mem
    intro i hi
    have out : i ∉ B j := fun hi' => ne (((p j).unique i).unique ⟨mem, hi⟩ ⟨(hb j).1, hi'⟩)
    exact e i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨by rintro rfl; exact out (hb j).2, Finset.mem_univ _⟩,
      fun h => out (Finset.mem_erase.mp h).2⟩)
  let G : System (Finset.univ.erase s) V F l :=
    ⟨fun j => (B j).erase s, fun j => Finset.erase_subset_erase s (Finset.subset_univ _), g, gd⟩
  have residual (v : V) : rows s U v - f v • H ∈ G.space := by
    refine (G.mem _).mpr ⟨fun j => rows s (a j (B j)) v,
      fun j => (ha j _ (hb j).1).row s v, ?_⟩
    funext x
    have fixed : H (Function.update x s v) = H x :=
      congrFun (dep.fixed (s := s) (by simp) v) x
    have h := eq (Function.update x s v)
    simp only [Function.update_self, fixed] at h
    change U (Function.update x s v) - f v * H x = _
    rw [h, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.prod_erase_mul _ _ (hb j).1]
    exact congrArg (· * a j (B j) (Function.update x s v))
      (congrFun ((gd j).fixed (s := s) (by simp) v) x)
  obtain ⟨P, reflect⟩ := transfer_failure (RingHom.id F) len G
  refine ⟨P, fun hp => essential ?_, fun v => (reflect _).mpr (residual v)⟩
  have hH := (reflect H).mp hp
  have allRows (v : V) : rows s U v ∈ G.space := by
    simpa only [sub_add_cancel] using G.space.add_mem (residual v) (G.space.smul_mem (f v) hH)
  choose u hu rep using fun v => (G.mem _).mp (allRows v)
  let b (j : Fin l) (C : Finset I) (x : I → V) := if C = B j then u (x s) j x else a j C x
  refine ⟨b, ?_, ?_⟩
  · intro j C hc x y e
    by_cases he : C = B j
    · subst C
      simp only [b, ite_true, e s (hb j).2]
      exact hu _ j x y fun i hi => e i (Finset.mem_erase.mp hi).2
    · simp only [b, ite_eq_right he, ha j C hc x y e]
  · intro x
    have hx := congrFun (rep (x s)) x
    change U (Function.update x s (x s)) = _ at hx
    rw [Function.update_eq_self, Finset.sum_apply] at hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.prod_erase_mul _ _ (hb j).1]
    change g j x * u (x s) j x = _
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (by simp [b])
    intro C hc
    simp [b, (Finset.mem_erase.mp hc).1]

#check singleton_witness
#print axioms singleton_witness
end SliceCore.Block
