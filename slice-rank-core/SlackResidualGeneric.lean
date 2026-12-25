module

public import SlackResidual
public import SlackGeneric

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior.Layout
open Classical Finset Module Submodule JointKernel Rectangular.Slack

variable {n m t q r : ℕ} {I V X Y Z K H F : Type} [Field K] [Field F] [Algebra K F]
  {A : Finset I} (B : Layout I V X Y Z m) (G : System A V K t) (z : H → Fin m → Z)

/-- The multiplier coefficients are allowed to depend on the fresh readings. -/
def extendedSum (u : Fin t → Table I V F) : Table I V F :=
  fun p => ∑ j, algebraMap K F (G.g j p) * u j p

private theorem project_sum (u : Fin t → Table I V F) (hu : ∀ j, On (G.D j) (u j))
    (p : F →+ K) (lin : ∀ a x, p (algebraMap K F a * x) = a * p x) :
    (fun v => p (extendedSum G u v)) ∈ G.space := by
  refine (G.mem _).mpr ⟨fun j v => p (u j v),fun j v w eq => congrArg p (hu j v w eq),?_⟩
  funext v
  simp only [extendedSum, map_sum, lin, Finset.sum_apply, Pi.mul_apply]

variable [Fintype X] [Fintype Y] [Fintype H]

/-- Taking arbitrary ground-field coefficients respects all retained column
zeros. Thus it is the extension of the small residual space that suffices,
not just the space of residuals with ground-field multipliers. -/
theorem extended_residual (u : Fin t → Table I V F) (hu : ∀ j, On (G.D j) (u j))
    (y : Fin r → Y) (zero : ∀ h j x, B.fibre (extendedSum G u) (z h) x (y j) = 0) :
    B.readBox z (extendedSum G u) ∈ extendMatrices F
      (B.residual G z (fun j => LinearMap.proj (y j))) := by
  let W := B.residual G z (fun j => LinearMap.proj (y j))
  let flat := (LinearEquiv.curry K K X (Y × H)).symm.toLinearMap
  let M := B.readBox z (extendedSum G u)
  have mem : (fun p : X × Y × H => M p.1 p.2) ∈ extendSpace (algebraMap K F) (W.map flat) := by
    apply coefficient_mem
    intro p hp
    exact ⟨_, B.mem_residual_cols G z (project_sum G u hu p hp) y (fun h j x => by
      change p (B.fibre (extendedSum G u) (z h) x (y j)) = 0
      rw [zero,map_zero]),rfl⟩
  let curry := (LinearEquiv.curry F F X (Y × H)).toLinearMap
  have le : (extendSpace (algebraMap K F) (W.map flat)).map curry ≤ extendMatrices F W := by
    rw [extendSpace, map_span]
    apply span_le.mpr
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    obtain ⟨a,ha,eq⟩ := w.property
    obtain ⟨w,hw⟩ := w
    change flat a = w at eq
    subst w
    exact subset_span ⟨⟨a,ha⟩,rfl⟩
  exact le (mem_map_of_mem mem)

variable [Fintype I] [DecidableEq I] {σ : I ≃ Fin n}

/-- Neither low axis allowed: arbitrary extended multipliers vanish on the
box if the fresh scalar compression of the restricted table vanishes. -/
theorem neither_generic (hn : 3 ≤ n) (hq : 0 < q) (size : t ≤ q)
    (two : ∀ j, (G.D j).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ)
    (a : Fin (Widths.neither q n) → X × Y × H → F)
    (fresh : AlgebraicIndependent K (Function.uncurry a))
    (u : Fin t → Table I V F) (hu : ∀ j, On (G.D j) (u j))
    (zero : (Matrix.of a).mulVecLin (fun p => B.fibre (extendedSum G u) (z p.2.2) p.1 p.2.1) = 0) :
    ∀ h, B.fibre (extendedSum G u) (z h) = 0 := by
  let M (p : X × Y × H) := B.fibre (extendedSum G u) (z p.2.2) p.1 p.2.1
  have mem : M ∈ extendSpace (algebraMap K F) (B.flattened G z) := by
    apply coefficient_mem
    intro p hp
    exact B.mem_flattened G z (project_sum G u hu p hp)
  have inj := generic_linear _ (B.neither_dimension G z hn hq size two align fit) a fresh
  have eq : M = 0 := inj mem (zero_mem _) (zero.trans (map_zero _).symm)
  exact fun h => funext fun x => funext fun y => congrFun eq (x,y,h)

/-- Only the row axis allowed: test the retained actual columns and use one
fresh complementary map, the same on every row. -/
theorem one_generic (hn : 3 ≤ n) (hq : 0 < q) (size : t ≤ q)
    (two : ∀ j, (G.D j).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ)
    (y : Fin r → Y) (detect : Detects (B.localPair G) (0 : Fin 0 → _) (fun j => LinearMap.proj (y j)))
    (a : Fin (Widths.remote q n) → Y × H → F) (fresh : AlgebraicIndependent K (Function.uncurry a))
    (u : Fin t → Table I V F) (hu : ∀ j, On (G.D j) (u j))
    (cols : ∀ h j x, B.fibre (extendedSum G u) (z h) x (y j) = 0)
    (zero : columnEvaluation a (B.readBox z (extendedSum G u)) = 0) :
    ∀ h, B.fibre (extendedSum G u) (z h) = 0 := by
  have inj := generic_compression _ (B.one_dimension G z hn hq size two align fit detect) a fresh
  have eq : B.readBox z (extendedSum G u) = 0 := inj (B.extended_residual G z u hu y cols)
    (zero_mem _) (zero.trans (map_zero _).symm)
  exact fun h => funext fun x => funext fun b => congrFun (congrFun eq x) (b,h)

#check extended_residual
#print axioms extended_residual
#check neither_generic
#print axioms neither_generic
#check one_generic
#print axioms one_generic
end SliceCore.Block.SlackInterior.Layout
