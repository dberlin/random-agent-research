module

public import JointChart
public import PairTests

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t : ℕ} {V K J : Type} [Field K]
  {G : System (univ : Finset (Fin m)) V K t}

omit [Field K] in
theorem on_univ (u : Table (Fin m) V K) : On univ u :=
  fun _ _ h => congrArg u (funext fun i => h i (mem_univ i))

theorem pencil_fixed (hm : 2 ≤ m) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (u : Table (Fin m) V K) : ∀ j, ((G.pencil u (on_univ u)).D j).card + 2 ≤ m := by
  intro j
  cases j using Fin.cases with
  | zero => simpa [System.pencil] using hm
  | succ i => simpa [System.pencil] using fixed i

/-- The new multiplier has empty domain, so it contributes just the target line. -/
theorem pencil_space (G : System (univ : Finset (Fin m)) V K t) (u : Table (Fin m) V K) :
    (G.pencil u (on_univ u)).space = G.space ⊔ Submodule.span K {u} := by
  apply le_antisymm
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := ((G.pencil u (on_univ u)).mem _).mp hv
    rw [Fin.sum_univ_succ]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
    · have h : On ∅ (a 0) := by simpa [System.pencil] using ha 0
      change u * a 0 ∈ Submodule.span K {u}
      apply Submodule.mem_span_singleton.mpr
      by_cases hx : Nonempty (Fin m → V)
      · obtain ⟨x⟩ := hx
        refine ⟨a 0 x, funext fun y => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, h x y (by simp), mul_comm]
      · exact ⟨0, funext fun y => (hx ⟨y⟩).elim⟩
    · refine (G.mem _).mpr ⟨fun j => a j.succ, fun j => ?_, ?_⟩
      · simpa [System.pencil] using ha j.succ
      · simp [System.pencil]
  · have hu : u ∈ (G.pencil u (on_univ u)).space := by
      simpa using G.pencil_mem u (on_univ u) 0 G.space.zero_mem
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    intro v hv
    simpa using (G.pencil u (on_univ u)).space.sub_mem hu (G.pencil_mem u (on_univ u) v hv)

variable [Fintype V] [Fintype J] [LinearOrder J]

/-- The quotient can have any dimension. All terms with a free axis must
already belong to the space being quotiented out. -/
def IncludesProper (G : System (univ : Finset (Fin m)) V K t)
    (W : Submodule K (Table (Fin m) V K)) : Prop :=
  ∀ j, (G.D j).Nonempty → ∀ v, On (G.D j) v → G.g j * v ∈ W

omit [Fintype V] in
theorem pencil_proper (G : System (univ : Finset (Fin m)) V K t) (u : Table (Fin m) V K) :
    IncludesProper (G.pencil u (on_univ u)) G.space := by
  intro j hj v hv
  cases j using Fin.cases with
  | zero => simp [System.pencil] at hj
  | succ i =>
    have h : On (G.D i) v := by simpa [System.pencil] using hv
    simpa [System.pencil] using G.term i v h

/-- Separate any nonzero quotient class using only the common ambient pivots. -/
theorem separator (G : System (univ : Finset (Fin m)) V K t) (e : (Fin m → V) ≃ J)
    {W : Submodule K (Table (Fin m) V K)} (sub : W ≤ G.space) (proper : IncludesProper G W)
    (u : Table (Fin m) V K) (mem : u ∈ G.space) (hu : u ∉ W) :
    ∃ f : Table (Fin m) V K, KillsProper G f ∧
      (∀ x, f x ≠ 0 → x ∈ pivots G e) ∧
      (∀ v ∈ W, (∑ x, f x * v x) = 0) ∧ (∑ x, f x * u x) = 1 := by
  have inj : Function.Injective (fun v : Table (Fin m) V K => fun j => reading e j v) := by
    intro v w eq
    funext x
    have h : v (e.symm (e x)) = w (e.symm (e x)) := congrFun eq (e x)
    simpa using h
  obtain ⟨c, supp, zero, one⟩ := normalProbe (reading e) inj W u hu
  have inc : W ⊔ Submodule.span K {u} ≤ G.space :=
    sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
  have reindex (v : Table (Fin m) V K) :
      (∑ x, c (e x) * v x) = ∑ j, c j * reading e j v := by
    change _ = ∑ j, c j * v (e.symm j)
    simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun j => c j * v (e.symm j))
  have kill (v) (hv : v ∈ W) := (reindex v).trans (zero v hv)
  refine ⟨fun x => c (e x), fun j hj v hv => kill _ (proper j hj v hv), ?_,
    kill, (reindex u).trans one⟩
  intro x hx
  obtain ⟨v,ne,early⟩ := mem_probePivots.mp (not_not.mp (fun h => hx (supp (e x) h)))
  exact mem_probePivots.mpr ⟨⟨v.val,inc v.property⟩,ne,early⟩

#check on_univ
#print axioms on_univ
#check pencil_fixed
#print axioms pencil_fixed
#check pencil_space
#print axioms pencil_space
#check pencil_proper
#print axioms pencil_proper
#check separator
#print axioms separator
end SliceCore.Block.Joint
