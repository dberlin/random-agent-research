module
public import LinkedFirstSystem
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.First
open Classical Finset PrimaryBuild
variable {k : ℕ} {O F : Type} [Field F]

/-- Intrinsic subspace X₀ ⊗ Y₀ ⊗ C₀ ⊗ D: the only unconstrained letter
outside the support test is the final input D. -/
def Pure (j : O) (f : (∀ i, Space k O i) → F) : Prop :=
  Dep (univ.erase o) f ∧ ∀ q, (¬ ∀ i ∈ A, q i ∈ Set.range (left j i)) → f q = 0

private def addr (j : O) (p : P k) : ∀ i, Space k O i :=
  tuple (.inl p.1.1) (.inl p.1.2.1) (.inl p.1.2.2) p.2 j

private theorem unique_addr (j : O) (q : ∀ i, Space k O i)
    (hq : ∀ i ∈ A, q i ∈ Set.range (left j i)) :
    ∃! p : P k, ∀ i ∈ univ.erase o, q i = addr j p i := by
  obtain ⟨u,hu⟩ := hq x (by decide)
  obtain ⟨v,hv⟩ := hq y (by decide)
  obtain ⟨w,hw⟩ := hq c (by decide)
  refine ⟨((u,v,w),q d),?_,?_⟩
  · rintro (_|⟨_|_,_|_⟩) h
    · exact ((mem_erase.mp h).1 rfl).elim
    · exact hu.symm
    · exact hv.symm
    · exact hw.symm
    · rfl
  · rintro ⟨⟨u',v',w'⟩,z⟩ hit
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (hit d (by decide)).symm
    · exact (left_inj j x (by decide) (hu.trans (hit x (by decide)))).symm
    · exact (left_inj j y (by decide) (hv.trans (hit y (by decide)))).symm
    · exact (left_inj j c (by decide) (hw.trans (hit c (by decide)))).symm

private theorem expand (j : O) {f : (∀ i, Space k O i) → F} (hf : Pure j f) :
    f = ∑ p : P k, f (addr j p) • point (univ.erase o) F (addr j p) := by
  funext q
  rw [Finset.sum_apply]
  by_cases hq : ∀ i ∈ A, q i ∈ Set.range (left j i)
  · obtain ⟨p,hp,unique⟩ := unique_addr j q hq
    rw [sum_eq_single_of_mem p (mem_univ _)]
    · simp only [Pi.smul_apply,smul_eq_mul,point,ite_eq_left hp,mul_one,hf.1 q _ hp]
    · intro v _ ne
      have bad : ¬ ∀ i ∈ univ.erase o, q i = addr j v i := fun h => ne (unique _ h)
      simp only [Pi.smul_apply,point,ite_eq_right bad,smul_zero]
  · rw [hf.2 q hq]
    symm
    refine sum_eq_zero fun p _ => ?_
    have bad : ¬ ∀ i ∈ univ.erase o, q i = addr j p i := by
      intro hit
      apply hq
      intro i hi
      simp only [A,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact ⟨p.1.2.2,(hit c (by decide)).symm⟩
      · exact ⟨p.1.2.1,(hit y (by decide)).symm⟩
      · exact ⟨p.1.1,(hit x (by decide)).symm⟩
    simp only [Pi.smul_apply,point,ite_eq_right bad,smul_zero]

variable [NeZero (t k+k)]

theorem pure_span (j : O) {R : BasisRow k → (∀ i, Left k i) → F}
    (span : ∀ p, point A F p ∈ Submodule.span F (Set.range R))
    (dep : ∀ p, Dep (univ.erase o) (rows A R (left j) letter p))
    (f : (∀ i, Space k O i) → F) :
    f ∈ Submodule.span F (Set.range (rows A R (left j) letter)) ↔ Pure j f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨p,rfl⟩ := h
      exact ⟨dep p,fun _ h => mul_eq_zero_of_left (ite_eq_right h) _⟩
    | zero => exact ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
    | add _ _ _ _ h h' =>
      exact ⟨fun u v hv => congrArg₂ (· + ·) (h.1 u v hv) (h'.1 u v hv),
        fun q hq => by rw [Pi.add_apply,h.2 q hq,h'.2 q hq,zero_add]⟩
    | smul a _ _ h =>
      exact ⟨fun u v hv => congrArg (a • ·) (h.1 u v hv),
        fun q hq => by rw [Pi.smul_apply,h.2 q hq,smul_zero]⟩
  · intro hf
    rw [expand j hf]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    let y₀ : ∀ i, Left k i := tuple p.1.1 p.1.2.1 p.1.2.2 () ()
    have hit : ∀ i ∈ A, addr j p i = left j i (y₀ i) := by
      intro i hi; simp only [A,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> rfl
    convert span_step (left_inj j) letter (span y₀) hit (z := p.2) rfl using 2
    ext i; rcases i with _|⟨_|_,_|_⟩ <;> simp [A,x,y,c,d,o]

/-- The witness forms give a dual basis on the entire first sector. The
ambient generated subspace meets it exactly in the stated hyperplane. -/
theorem sector (F : Type) [Field F] (hk : 2 ≤ k) (j : O) :
    ∃ (L : Fin (cost k) → Cut Axis) (R : P k → (∀ i, Space k O i) → F),
      (∀ i, o ∉ (L i).fixed) ∧ LinearIndependent F R ∧
      (∀ f, f ∈ Submodule.span F (Set.range R) ↔ Pure j f) ∧
      ∀ s : P k, ∃ (g : Fin (cost k) → (∀ i, Space k O i) → F)
        (φ : ((∀ i, Space k O i) → F) →ₗ[F] F), Fixed L g ∧
        (∀ p, φ (R p) = if p = s then 1 else 0) ∧ (∀ u, Free L u → φ (eval g u) = 0) ∧
        ∀ f, Pure j f → (Gen L g f ↔ φ f = 0) := by
  let : NeZero (t k) := ⟨(Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k)).ne'⟩
  obtain ⟨L,R,early,span,⟨dep,sys⟩,_⟩ := core F hk j
  let B := rows A R (left j) letter
  have pure := pure_span j span (fun p u v h => dep p u v (fun i hi => h i
    (by simpa only [mem_erase,mem_univ] using hi)))
  have dual (s : P k) : ∃ (g : Fin (cost k) → (∀ i, Space k O i) → F)
      (φ : ((∀ i, Space k O i) → F) →ₗ[F] F), Fixed L g ∧
      (∀ p, φ (B p) = if p = s then 1 else 0) ∧ (∀ u, Free L u → φ (eval g u) = 0) ∧
      ∀ f, Pure j f → (Gen L g f ↔ φ f = 0) := by
    obtain ⟨g,φ,dg,other,kill,one⟩ := sys s
    refine ⟨g,φ,dg,?_,kill,fun f hf => exact_on_span other kill one ((pure f).mpr hf)⟩
    intro p
    by_cases eq : p = s
    · subst p; exact one.trans (ite_eq_left rfl).symm
    obtain ⟨u,du,h⟩ := other p eq
    exact (congrArg φ h).trans ((kill _ du).trans (ite_eq_right eq).symm)
  refine ⟨L,B,early,?_,pure,dual⟩
  apply Fintype.linearIndependent_iff.mpr
  intro w hw s
  obtain ⟨_,φ,_,pair,_⟩ := dual s
  simpa [map_sum,pair] using congrArg φ hw

#check pure_span
#print axioms pure_span
#check sector
#print axioms sector
end SliceCore.Block.Joint.TwoList.Linked.First
