module

public import SlackNestBox

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack.Box
open Classical Proxy
variable {I F : Type} [Field F] {X : I → Type} {A B : Box F X}

/-- Apply a decoder to every fibre, for possibly unequal alphabets. -/
def axis (A : Box F X) (i : I) : Module.End F ((∀ i, X i) → F) where
  toFun T x := (A.decoder i).lift (fun v => T (Function.update x i v)) (x i)
  map_add' T U := by
    funext x
    exact congrFun (map_add (A.decoder i).lift (fun v => T (Function.update x i v))
      (fun v => U (Function.update x i v))) (x i)
  map_smul' a T := by
    funext x
    exact congrFun (map_smul (A.decoder i).lift a (fun v => T (Function.update x i v))) (x i)

variable (T : (∀ i, X i) → F)

theorem Inside.axis_fix (h : A.Inside B) (i : I) : B.axis i (A.axis i T) = A.axis i T := by
  funext x
  simp only [axis, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, Function.update_idem]
  exact congrFun (DFunLike.congr_fun (h.absorb i).2 (fun v => T (Function.update x i v))) (x i)

private theorem axis_value (A : Box F X) (i : I) (x : ∀ i, X i) :
    A.axis i T x = ∑ v ∈ A.letters i,
      T (Function.update x i v) * (A.decoder i).lift (Pi.single v 1) (x i) := by
  simp only [axis, LinearMap.coe_mk, AddHom.coe_mk]
  rw [interpolate]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Distinct axes commute without any compatibility assumption on the boxes. -/
theorem axis_commute (A B : Box F X) {i j : I} (ne : i ≠ j) :
    A.axis i (B.axis j T) = B.axis j (A.axis i T) := by
  funext x
  simp only [axis_value, Function.update_of_ne ne, Function.update_of_ne ne.symm,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  rw [Function.update_comm ne, mul_right_comm]

def applyAxes (A : Box F X) : List I → Module.End F ((∀ i, X i) → F)
  | [] => LinearMap.id
  | i :: is => (A.axis i).comp (applyAxes A is)

private theorem applyAxes_agree (A : Box F X) (axes : List I) (x : ∀ i, X i)
    (hx : ∀ i, x i ∈ A.letters i) : A.applyAxes axes T x = T x := by
  induction axes with
  | nil => rfl
  | cons i is ih =>
    rw [applyAxes, LinearMap.comp_apply]
    simp only [axis, LinearMap.coe_mk, AddHom.coe_mk, (A.decoder i).section_eq _ _ (hx i),
      Function.update_eq_self, ih]

private theorem applyAxes_fix (A : Box F X) (i : I) (axes : List I) (hi : i ∈ axes) :
    A.axis i (A.applyAxes axes T) = A.applyAxes axes T := by
  induction axes with
  | nil => simp at hi
  | cons j js ih =>
    rw [applyAxes, LinearMap.comp_apply]
    by_cases e : i = j
    · subst j; exact (Inside.refl A).axis_fix _ i
    · rw [axis_commute _ _ _ e, ih (by simpa [e] using hi)]

variable [Fintype I]

/-- The projection on whole tables is a linear endomorphism. -/
def project (A : Box F X) : Module.End F ((∀ i, X i) → F) :=
  A.applyAxes Finset.univ.toList

theorem project_agree (A : Box F X) (x : ∀ i, X i) (hx : ∀ i, x i ∈ A.letters i) :
    A.project T x = T x := applyAxes_agree T A _ x hx

theorem project_fix (A : Box F X) (i : I) : A.axis i (A.project T) = A.project T :=
  applyAxes_fix T A i Finset.univ.toList (by simp)

/-- Identification with the paper's decoder, for any order covering all axes. -/
theorem decode_eq (A : Box F X) (axes : List I) (all : ∀ i, i ∈ axes) :
    Rect.decode A.decoder T axes = A.project T :=
  Rect.reconstruct A.decoder T _ (A.project_agree T) (fun i => congrFun (A.project_fix T i)) axes all

private theorem unique (A : Box F X) (U : (∀ i, X i) → F)
    (agree : ∀ x, (∀ i, x i ∈ A.letters i) → U x = T x)
    (fix : ∀ i, A.axis i U = U) : A.project T = U := by
  rw [← A.decode_eq T Finset.univ.toList (by simp)]
  exact Rect.reconstruct A.decoder T U agree (fun i => congrFun (fix i)) _ (by simp)

/-- Commutation on whole ambient tables, not only on the given system. -/
theorem Inside.commute (h : A.Inside B) :
    A.project.comp B.project = A.project ∧ B.project.comp A.project = A.project := by
  constructor
  · apply LinearMap.ext
    intro U
    apply unique
    · intro x hx
      rw [A.project_agree U x hx, B.project_agree U x (fun i => h.coords i (hx i))]
    · exact A.project_fix U
  · apply LinearMap.ext
    intro U
    apply unique
    · exact fun _ _ => rfl
    · intro i
      have hh := h.axis_fix (A.project U) i
      rwa [A.project_fix U i] at hh

#check decode_eq
#print axioms decode_eq
#check Inside.commute
#print axioms Inside.commute
end SliceCore.Block.Rectangular.Slack.Box
