import ProjectedCounting.Algorithm

/-! Input interface: only total degree at most two is assumed. Polarization
constructs the hidden, visible and mixed parts used by the algorithm. -/
namespace ProjectedCounting
open scoped Classical
noncomputable section

variable {Y L X V : Type*} [AddCommGroup Y] [Module Bit Y]
    [AddCommGroup L] [Module Bit L] [AddCommGroup X] [Module Bit X]
    [AddCommGroup V] [Module Bit V]

private def pol (f : Y → Dual₂ L) (u v : Y) := f (u+v) - f u - f v + f 0

omit [Module Bit Y] in
private theorem pol_comm (f : Y → Dual₂ L) (u v : Y) : pol f u v = pol f v u := by
  unfold pol
  rw [add_comm u v]
  abel

omit [Module Bit Y] in
private theorem pol_add (f : Y → Dual₂ L) (hf : ∀ l, DegreeLE 2 (fun y => f y l))
    (u v w : Y) : pol f u (v+w) = pol f u v + pol f u w := by
  apply LinearMap.ext
  intro l
  have e := hf l u v w 0
  simp only [delta, zero_add, add_zero, add_comm w v, add_comm _ u] at e
  simp only [pol, LinearMap.sub_apply, LinearMap.add_apply]
  linear_combination e

private def block (f : Y → Dual₂ L) (hf : ∀ l, DegreeLE 2 (fun y => f y l))
    (i : X →ₗ[Bit] Y) (j : V →ₗ[Bit] Y) : X →ₗ[Bit] L →ₗ[Bit] Dual₂ V :=
  let B : X →ₗ[Bit] V →ₗ[Bit] Dual₂ L := LinearMap.mk₂ Bit (fun x v => pol f (i x) (j v))
    (by
      intro x y v
      rw [map_add, pol_comm, pol_add f hf, pol_comm f (j v), pol_comm f (j v)])
    (by intro a x v; rcases bit_cases a with rfl|rfl <;> simp [pol])
    (by intro x v w; rw [map_add, pol_add f hf])
    (by intro a x v; rcases bit_cases a with rfl|rfl <;> simp [pol])
  { toFun := fun x => (B x).flip
    map_add' := by intro x y; ext l v; simp
    map_smul' := by intro a x; ext l v; simp }

variable (q : X × V → Dual₂ L) (hq : ∀ l, DegreeLE 2 (fun y => q y l))

/-- Split any vector of quadratic equations, including inhomogeneous ones. -/
def splitSystem : System L X V where
  Q v := q (0,v) - q 0
  P := (block q hq (LinearMap.inr Bit X V) (LinearMap.inr Bit X V)).flip
  polarQ := by
    intro l v h
    change (q (0,v+h) - q 0) l = (q (0,v) - q 0) l + (q (0,h) - q 0) l + pol q (0,h) (0,v) l
    rw [pol_comm]
    simp only [pol, Prod.mk_add_mk, zero_add, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  cross := block q hq (LinearMap.inl Bit X V) (LinearMap.inr Bit X V)
  linear := 0
  C x := q (x,0) - q 0
  R := (block q hq (LinearMap.inl Bit X V) (LinearMap.inl Bit X V)).flip
  polarC := by
    intro l x h
    change (q (x+h,0) - q 0) l = (q (x,0) - q 0) l + (q (h,0) - q 0) l + pol q (h,0) (x,0) l
    rw [pol_comm]
    simp only [pol, Prod.mk_add_mk, zero_add, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  offset := q 0

theorem split_eval (x : X) (v : V) : (splitSystem q hq).eval x v = q (x,v) := by
  apply LinearMap.ext
  intro l
  change (q (0,v) - q 0) l + (pol q (x,0) (0,v) l + 0) + (q (x,0) - q 0 + q 0) l = q (x,v) l
  simp only [pol, Prod.mk_add_mk, zero_add, add_zero, LinearMap.sub_apply, LinearMap.add_apply]
  abel

variable [Fintype X] [Fintype V] [Fintype L] [FiniteDimensional Bit V] [FiniteDimensional Bit L]
  [Fintype (Dual₂ V)] [Fintype (Dual₂ L)]

/-- Count distinct visible inputs with at least one hidden solution. -/
theorem projected_count_correct : (splitSystem q hq).count =
    (Finset.univ.filter fun x => ∃ v, q (x,v) = 0).card := by
  rw [System.count_correct]
  simp only [split_eval]

end
end ProjectedCounting
