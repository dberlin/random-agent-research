module

public import JointChart
public import JointColumns
public import JointCrossing
public import JointKill

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t H q : ℕ} {V K J : Type} [Fintype V] [Field K] [Fintype J] [LinearOrder J]
  {I : Finset (Fin m)} {idx : Fin m → V → ℕ} {f : Table (Fin m) V K}
  {G : System (univ : Finset (Fin m)) V K t} {e : (Fin m → V) ≃ J}
  {z : Fin m → V}

/-- The high test uses the original space, not a separate generator system
for each cell or a separate choice of multipliers for each low position. -/
theorem system_tests (p : Initial idx I (H+1)) (b : V) (size : t ≤ q)
    (outside : ∃ a, a ∉ I) (kill : KillsProper G f) (down : Down idx (pivots G e))
    (supp : ∀ x, f x ≠ 0 → x = z ∨ x ∈ pivots G e) :
    ∃ tests : SliceTests idx f I H q, tests.bad = omitted idx I H z := by
  let C := fun j : Remote G I => crossing p b (G.D j) (G.g j)
  refine ⟨{ h := p.h, L := Fin t × Row I V, G := Remote G I, A := locals G I b,
            C := C, bad := omitted idx I H z, single := omitted_single, interp := ?_,
            annihilate := fun l d => kill.column_zero outside b l.1 l.2 d,
            cross := fun j => crossing_omit p b _ _ j.property, count := ?_,
            axes := fun j => crossing_physical p b _ _ }, rfl⟩
  · intro v
    obtain ⟨g,hg,hit⟩ := cube_interpolate p down supp v
    obtain ⟨u,hu,rfl⟩ := (G.mem g).mp hg
    choose w hw using fun j : Remote G I => crossing_term p b (G.g j) (u j) (fixed_on G j) (hu j)
    refine ⟨fun y l => u l.1 (combine I l.2 (p.place y)),w,?_⟩
    intro y x hx
    refine Eq.trans ?_ (hit y x hx)
    unfold generated
    exact (congrArg (_ + ·) (sum_congr rfl fun j _ => hw j y x)).trans
      (split_eval G b u hu x (p.place y))
  · exact (Fintype.card_le_of_injective (fun j : Remote G I => j.val) Subtype.val_injective).trans
      ((Fintype.card_fin t).le.trans size)

/-- At a genuine split the active cell itself supplies a high tuple and a
letter for padding, even when the ambient alphabet was not assumed inhabited. -/
theorem system_tested {T : Fin m → ℕ} (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ q) (kill : KillsProper G f) (down : Down idx (pivots G e))
    (supp : ∀ x, f x ≠ 0 → x = z ∨ x ∈ pivots G e) : Tested idx f q T := by
  intro c hc d _ more high
  obtain ⟨x,_,hx⟩ := mem_cells.mp hc
  let σ := Tuple.sort c
  let I := firstAxes σ (d.val+1)
  have outside : ∃ a, a ∉ I := ⟨_,notMem_firstAxes σ ⟨d.val+1,more⟩⟩
  have hi (a : {a // a ∉ I}) : T d < idx a (x a) := by
    have lt : d < σ.symm a.val := by
      have h := a.property
      change a.val ∉ firstAxes σ (d.val+1) at h
      rw [mem_firstAxes] at h
      omega
    have law : ∀ j > d, T d < idx (σ j) (x (σ j)) := fun j hj => high j hj _ (hx _)
    simpa only [Equiv.apply_symm_apply] using law (σ.symm a.val) lt
  obtain ⟨p⟩ := initial_exists gap outside (show High idx I (T d) from ⟨fun a => x a.val,hi⟩)
  obtain ⟨tests,_⟩ := system_tests p (x d) size outside kill down supp
  exact ⟨tests⟩

#check system_tests
#print axioms system_tests
#check system_tested
#print axioms system_tested
end SliceCore.Block.Joint
