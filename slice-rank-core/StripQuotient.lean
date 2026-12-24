module

public import ProbeBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {F X Y : Type} [Field F]

private def unitVec (x : X) : X → F := fun z => if x = z then 1 else 0

private def stripMap (p : Module.End F (X → F)) (q : Module.End F (Y → F)) :
    Module.End F (X → Y → F) where
  toFun M x y := p (fun z => q (M z) y) x
  map_add' M N := by
    funext x y
    change p (fun z => q (M z + N z) y) x = _ + _
    simp only [map_add, Pi.add_apply]
    exact congrFun (map_add p (fun z => q (M z) y) (fun z => q (N z) y)) x
  map_smul' c M := by
    funext x y
    change p (fun z => q (c • M z) y) x = c • _
    simp only [map_smul, Pi.smul_apply]
    exact congrFun (map_smul p c (fun z => q (M z) y)) x

private theorem stripMap_outer (p : Module.End F (X → F)) (q : Module.End F (Y → F))
    (u : X → F) (v : Y → F) :
    stripMap p q (fun x y => u x * v y) = fun x y => p u x * q v y := by
  funext x y
  change p (fun z => q (u z • v) y) x = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_comm _ (q v y)]
  exact congrFun (map_smul p (q v y) u) x

variable [Fintype X] [Fintype Y]

private theorem grid_eval (f : Dual F (X → Y → F)) (M : X → Y → F) :
    f M = ∑ x, ∑ y, f (fun z w => unitVec x z * unitVec y w) * M x y := by
  have expand : M = ∑ x, ∑ y, M x y •
      (fun z w => (unitVec x z : F) * unitVec y w) := by
    funext z w
    simp [Finset.sum_apply, unitVec, mul_ite]
  conv_lhs => rw [expand]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def probe {n : ℕ} (a : Fin n → X → F) (b : Fin n → Y → F) :
    Dual F (X → Y → F) :=
  let entry (x : X) (y : Y) : Dual F (X → Y → F) :=
    { toFun := fun M => M x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ∑ i, ∑ x, ∑ y, (a i x * b i y) • entry x y

private theorem probe_apply {n : ℕ} (a : Fin n → X → F) (b : Fin n → Y → F)
    (M : X → Y → F) :
    probe a b M = ∑ i, ∑ x, ∑ y, a i x * b i y * M x y := by
  simp [probe, LinearMap.sum_apply]

private theorem pull_probe {n : ℕ} (a : Fin n → X → F) (b : Fin n → Y → F)
    (p : Module.End F (X → F)) (q : Module.End F (Y → F)) :
    ∃ (c : Fin n → X → F) (d : Fin n → Y → F), ∀ M : X → Y → F,
      probe a b (stripMap p q M) = ∑ i, ∑ x, ∑ y, c i x * d i y * M x y := by
  let c (i : Fin n) (x : X) := ∑ z, a i z * p (unitVec x) z
  let d (i : Fin n) (y : Y) := ∑ w, b i w * q (unitVec y) w
  refine ⟨c, d, fun M => ?_⟩
  rw [← probe_apply]
  change ((probe a b).comp (stripMap p q)) M = _
  rw [grid_eval, grid_eval (probe c d)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [LinearMap.comp_apply, stripMap_outer, probe_apply, probe_apply]
  simp only [unitVec, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold c d
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_mul_mul_comm _ _ _ _

/-- Separate a matrix outside a space containing both singleton strips and the
fixed generators. Only the fixed generators count towards the probe budget. -/
theorem strip_separator [Infinite F] (t : ℕ) (W : Submodule F (X → Y → F))
    (G : Fin t → X → Y → F) (L : Submodule F (X → F)) (R : Submodule F (Y → F))
    (T : X → Y → F) (outside : T ∉ W) (fixed : ∀ i, G i ∈ W)
    (outer : ∀ (u : X → F) (v : Y → F), u ∈ L ∨ v ∈ R → (fun x y => u x * v y) ∈ W) :
    ∃ f : Dual F (X → Y → F), (∀ i, f (G i) = 0) ∧
      (∀ (u : X → F) (v : Y → F), u ∈ L ∨ v ∈ R → f (fun x y => u x * v y) = 0) ∧
      f T ≠ 0 ∧ ∃ (a : Fin (Nat.sqrt (2*(t+1))) → X → F)
        (b : Fin (Nat.sqrt (2*(t+1))) → Y → F),
        ∀ M : X → Y → F, f M = ∑ i, ∑ x, ∑ y, a i x * b i y * M x y := by
  obtain ⟨A, hA⟩ := L.exists_isCompl
  obtain ⟨B, hB⟩ := R.exists_isCompl
  let p := A.projection L hA.symm
  let q := B.projection R hB.symm
  let P := stripMap p q
  obtain ⟨g, hg, kill⟩ := Submodule.exists_le_ker_of_notMem outside
  have preserve (M : X → Y → F) : g (P M) = g M := by
    change (g.comp P) M = g M
    rw [grid_eval, grid_eval g]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [LinearMap.comp_apply, stripMap_outer]
    congr 1
    symm
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply kill
    let u : X → F := unitVec x
    let v : Y → F := unitVec y
    have h := W.add_mem
      (outer (u - p u) v (.inl (Submodule.sub_projection_mem hA.symm u)))
      (outer (p u) (v - q v) (.inr (Submodule.sub_projection_mem hB.symm v)))
    convert h using 1
    funext z w
    simp only [Pi.sub_apply, Pi.add_apply, sub_mul, mul_sub, sub_add_sub_cancel, u, v]
  let D : Fin (t+1) → X → Y → F := Fin.cons (P T) (fun i => P (G i))
  let S := Submodule.span F (Set.range D)
  have dim : finrank F S ≤ t+1 :=
    (finrank_range_le_card (R := F) D).trans (Fintype.card_fin _).le
  obtain ⟨a, b, matchS⟩ := sqrt_test (t+1) S dim (g.comp S.subtype)
  let f := (probe a b).comp P
  have agree (M : X → Y → F) (h : P M ∈ S) : f M = g M := by
    rw [← preserve M]
    exact (probe_apply a b (P M)).trans (matchS ⟨P M, h⟩).symm
  refine ⟨f, fun i => ?_, fun u v huv => ?_, ?_, pull_probe a b p q⟩
  · rw [agree (G i) (Submodule.subset_span ⟨i.succ, by simp [D]⟩)]
    exact kill (fixed i)
  · change probe a b (stripMap p q _) = 0
    rw [stripMap_outer, probe_apply]
    rcases huv with hu | hv
    · simp [p, Submodule.projection_apply_of_mem_right hA.symm hu]
    · simp [q, Submodule.projection_apply_of_mem_right hB.symm hv]
  · rwa [agree T (Submodule.subset_span ⟨0, by simp [D]⟩)]

#check strip_separator
#print axioms strip_separator
end SliceCore.Block
