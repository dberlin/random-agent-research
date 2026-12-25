module
public import AuxiliaryPencilMatrix
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset

variable {I K L R Z F : Type} [Fintype I] [Fintype K] [Field F]
    {X : I → Type} {A C T : Finset I} {c : K → Cut I}
abbrev Tuple (X : I → Type) := ∀ i, X i
local notation "Pt" => Tuple X

/-- Joint contractions, in evaluation form so arbitrary multipliers (including
on later axes) can be read without a basis expansion. `C` is the complement
of the free contraction block `A \ C` within the active axes. -/
structure Frame (X : I → Type) (A C : Finset I) (c : K → Cut I) (L R F : Type) [Field F] where
  sub : C ⊆ A
  early : ∀ k, (c k).fixed ⊆ A
  g : K → (∀ i, X i) → F
  fixed : Fixed c g
  φ : L → ((∀ i, X i) → F) →ₗ[F] F
  kill : ∀ l u, Free c u → φ l (eval g u) = 0
  cover : ∀ f, Dep A f → (∀ l, φ l f = 0) → ∃ u, Free c u ∧ f = eval g u
  s : R → ∀ i, X i
  w : R → (∀ i, X i) → F
  v : L → R → (∀ i, X i) → F
  dw : ∀ r, Dep (A \ C) (w r)
  dv : ∀ l r, Dep C (v l r)
  dual : ∀ r t, w r (s t) = if r = t then 1 else 0
  read : ∀ l m r u, Dep (univ \ C) u → φ l (fun x => v m r x * u x) = if l = m then u (s r) else 0

/-- Generated rows supported on a prescribed prefix. -/
def rows (T : Finset I) (c : K → Cut I) (g : K → Pt → F) : Submodule F (Pt → F) where
  carrier := {f | Dep T f ∧ ∃ u, Free c u ∧ f = eval g u}
  zero_mem' := ⟨fun _ _ _ => rfl,0,fun _ _ _ _ => rfl,by ext; simp [eval]⟩
  add_mem' := by
    rintro f h ⟨df,u,du,rfl⟩ ⟨dh,v,dv,rfl⟩
    refine ⟨fun x y e => congrArg₂ (· + ·) (df x y e) (dh x y e),u+v,
      fun k x y e => congrArg₂ (· + ·) (du k x y e) (dv k x y e),?_⟩
    ext; simp [eval,mul_add,sum_add_distrib]
  smul_mem' := by
    rintro b f ⟨df,u,du,rfl⟩
    refine ⟨fun x y e => congrArg (b • ·) (df x y e),b • u,
      fun k x y e => congrArg (b • ·) (du k x y e),?_⟩
    ext; simp [eval,mul_sum,mul_left_comm]

theorem mem_rows {g : K → Pt → F} (k : K) (u : Pt → F) (du : Dep (c k).rest u)
    (df : Dep T (fun x => g k x * u x)) : (fun x => g k x * u x) ∈ rows T c g := by
  refine ⟨df,fun j => if j = k then u else 0,?_,?_⟩
  · intro j; dsimp only; split
    · subst j; exact du
    · exact fun _ _ _ => rfl
  · ext; simp [eval,ite_apply,mul_ite]

/-- A new pair of axes read as a single cell. -/
structure Layer (X : I → Type) (A T : Finset I) (Z : Type) where
  sub : A ⊆ T
  get : (∀ i, X i) → Z
  put : Z → (∀ i, X i) → (∀ i, X i)
  old : ∀ z x i, i ∈ A → put z x i = x i
  cell : ∀ z x, get (put z x) = z
  localGet : ∀ x y, (∀ i ∈ T \ A, x i = y i) → get x = get y
  localPut : ∀ z x y i, x i = y i → put z x i = put z y i
  restrict : ∀ z x y, (∀ i ∈ A, x i = y i) → ∀ i ∈ T, put z x i = put z y i
  back : ∀ x i, i ∈ T → put (get x) x i = x i

variable (P : Frame X A C c L R F) (G : Layer X A T Z)

def project : (Pt → F) →ₗ[F] (L → Z → F) :=
  LinearMap.pi fun l => LinearMap.pi fun z => (P.φ l).comp (LinearMap.funLeft F F (G.put z))

theorem project_apply (f : Pt → F) (l : L) (z : Z) :
    project P G f l z = P.φ l (fun x => f (G.put z x)) := rfl

theorem old_kill (u : K → Pt → F) (du : Free c u) : project P G (eval P.g u) = 0 := by
  funext l z
  let v (k : K) (x : Pt) := u k (G.put z x)
  have dv : Free c v := fun k x y e => du k _ _ (fun i hi => G.localPut z x y i (e i hi))
  rw [project_apply,show (fun x => eval P.g u (G.put z x)) = eval P.g v from ?_,P.kill l v dv]
  · rfl
  funext x
  exact sum_congr rfl fun k _ => congrArg (· * v k x) (P.fixed k _ x
    (fun i hi => G.old z x i (P.early k hi)))

theorem old_cover (f : Pt → F) (df : Dep T f) (zero : project P G f = 0) :
    ∃ u, Free c u ∧ f = eval P.g u := by
  have pick (z : Z) := P.cover (fun x => f (G.put z x)) (fun x y h => df _ _ (G.restrict z x y h))
    (fun l => congrFun (congrFun zero l) z)
  choose v dv eq using pick
  refine ⟨fun k x => v (G.get x) k x,fun k x y e => ?_,?_⟩
  · dsimp only
    rw [G.localGet x y (fun i hi => e i (mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hi).2 (P.early k h)⟩))]
    exact dv _ k x y e
  · funext x
    exact (df _ _ (G.back x)).symm.trans (congrFun (eq (G.get x)) x)

#check old_cover
#print axioms old_cover
end SliceCore.Block.Joint.TwoList.AuxPencil
