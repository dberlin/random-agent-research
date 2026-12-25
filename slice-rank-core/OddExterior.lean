module

public import CliqueLaplace
public import JointGenericRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Finset Module Submodule MvPolynomial
variable {k : Type} [Field k] {n t : ℕ}
local notation "R" => MvPolynomial (Fin n) k
local notation "E" => FractionRing (MvPolynomial (Fin n) k)

/-- Replace one row of the coordinate minor by the generic vector. -/
private def rowMap (a : Level n t) (i : Fin t) : MvPolynomial (Fin t × Fin n) k →+* R :=
  (aeval fun p : Fin t × Fin n => if p.1 = i then (X p.2 : R)
    else if slot a p.1 = p.2 then 1 else 0).toRingHom

private theorem rowMap_ker (a : Level n t) (i : Fin t) :
    (pencil (wedge k n t)).mulVec (rowMap a i ∘ minor k) = 0 := by
  let f := rowMap (k := k) a i
  funext s
  have h := congrArg f (laplace_zero (k := k) s i)
  have var (j : Fin n) : f (X (i,j)) = X j := by simp [f,rowMap]
  simp only [map_sum,map_mul,var,map_zero] at h
  simp only [pencil,Matrix.mulVec,dotProduct,Matrix.of_apply,sum_mul,Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wedge,Matrix.of_apply,map_sum,sum_mul,laplace,mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases eq : j = slot s l
  · rw [Finset.sum_eq_single (face s l)]
    · simp [eq,f,mul_assoc]
    · intro u _ ne
      simp [eq,ne]
    · simp
  · simp [eq]

private theorem rowMap_unit (a u : Level n t) (i : Fin t) :
    eval (fun j => if slot a i = j then (1 : k) else 0) (rowMap a i (minor k u)) =
      if u = a then 1 else 0 := by
  let f := (eval (fun j => if slot a i = j then (1 : k) else 0)).comp (rowMap a i)
  have var (l : Fin t) (j : Fin n) : f (X (l,j)) = if slot a l = j then 1 else 0 := by
    by_cases e : l = i
    · simp [f,rowMap,e]
    · by_cases h : slot a l = j <;> simp [f,rowMap,e,h]
  change f (minor k u) = _
  rw [minor,RingHom.map_det,RingHom.mapMatrix_apply]
  split
  · next eq =>
      subst u
      suffices (Matrix.of fun l j : Fin t => (X (l,slot a j) : MvPolynomial (Fin t × Fin n) k)).map f = 1 by
        rw [this,Matrix.det_one]
      ext l j
      simp [var,Matrix.one_apply]
  next ne =>
    have sub : ¬ u.val ⊆ a.val := fun h => ne (Subtype.ext (eq_of_subset_of_card_le h
      (by rw [level_card,level_card])))
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr sub
    obtain ⟨l,hl⟩ := slot_onto u (mem_sdiff.mp hj).1
    apply Matrix.det_eq_zero_of_column_eq_zero l
    intro b
    have neq := ne_of_mem_of_not_mem (slot_mem a b) (mem_sdiff.mp hj).2
    simp [hl,var,neq]

/-- The columns indexed by sets through `j` have independent kernel lifts:
    the minor on these same rows specializes to the identity at `e_j`. -/
private theorem rank_bound (j : Fin n) (t : ℕ) :
    genericRank (wedge k n t) ≤ (n-1).choose t := by
  classical
  let H := {a : Level n t // j ∈ a.val}
  let L := {a : Level n t // j ∉ a.val}
  choose i hi using fun a : H => slot_onto a.val a.property
  let V : Matrix (Level n t) H R := Matrix.of fun u a => rowMap a.val (i a) (minor k u)
  let m := algebraMap R E
  let M := (pencil (wedge k n t)).map m
  let g : R →+* k := eval (fun l => if j = l then 1 else 0)
  have diag : (V.map g).submatrix (Subtype.val : H → Level n t) id = 1 := by
    ext a b
    change g (rowMap b.val (i b) (minor k a.val)) = _
    have h := rowMap_unit (k := k) b.val a.val (i b)
    rw [hi b] at h
    simpa [g,Matrix.one_apply,Subtype.val_inj] using h
  have nz : ((V.map m).submatrix (Subtype.val : H → Level n t) id).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix]
    intro zero
    have eq := IsFractionRing.injective R E (zero.trans (map_zero m).symm)
    have h := g.map_det_submatrix V (Subtype.val : H → Level n t) id
    rw [eq,map_zero,diag,Matrix.det_one] at h
    exact zero_ne_one h
  have inside : LinearMap.range (V.map m).mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    have prod : pencil (wedge k n t) * V = 0 := by
      apply Matrix.ext
      intro s a
      exact congrFun (rowMap_ker (k := k) a.val (i a)) s
    change M.mulVec ((V.map m).mulVec v) = 0
    have eq : M * V.map m = 0 := by
      ext s a
      have h := congrArg m (congrArg (fun B => B s a) prod)
      simpa [M,Matrix.mul_apply] using h
    rw [Matrix.mulVec_mulVec,eq,Matrix.zero_mulVec]
  have dim : Fintype.card H ≤ finrank E (LinearMap.ker M.mulVecLin) :=
    (Matrix.rank_of_det_ne_zero nz).ge.trans ((Matrix.rank_submatrix_le _ _ _).trans
      (Submodule.finrank_mono inside))
  have total : M.rank + finrank E (LinearMap.ker M.mulVecLin) = Fintype.card (Level n t) := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi] at h
    exact h
  have split : Fintype.card H + Fintype.card L = Fintype.card (Level n t) := by
    have h : Fintype.card L = Fintype.card (Level n t) - Fintype.card H :=
      Fintype.card_subtype_compl (fun a : Level n t => j ∈ a.val)
    have le : Fintype.card H ≤ Fintype.card (Level n t) :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  let f : L → ↥((univ.erase j).powersetCard t) := fun a =>
    ⟨a.val.val,mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _,a.property⟩,level_card _⟩⟩
  have inj : Function.Injective f := by
    intro a b e
    have h := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext h)
  have cap := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at cap
  change M.rank ≤ _
  omega

private theorem independent (k : Type) [Field k] (ht : t < n) : LinearIndependent k (wedge k n t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have pos : 0 < #((univ.erase j).powersetCard t) := by
    rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  obtain ⟨u,mem⟩ := card_pos.mp pos
  obtain ⟨hu,sz⟩ := mem_powersetCard.mp mem
  have out : j ∉ u := fun h => (mem_erase.mp (hu h)).1 rfl
  let s : Level n (t+1) := ⟨insert j u,mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_insert_of_notMem out,sz]⟩⟩
  obtain ⟨i,hi⟩ := slot_onto s (j := j) (mem_insert_self _ _)
  have unique (l : Fin (t+1)) : face s i = face s l ↔ l = i := by
    refine ⟨fun h => ?_,by rintro rfl; rfl⟩
    by_contra ne
    have mem : slot s l ∈ (face s i).val := mem_erase.mpr ⟨(slot s).injective.ne ne, slot_mem _ _⟩
    rw [h] at mem
    exact (mem_erase.mp mem).1 rfl
  have h := congrArg (fun A : Matrix (Level n (t+1)) (Level n t) k => A s (face s i)) hc
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,wedge,Matrix.of_apply,unique,
    Matrix.zero_apply,mul_sum] at h
  rw [Finset.sum_comm] at h
  simp [mul_ite,hi] at h
  exact h

/-- The middle exterior space has the stated dimension and attains equality
    for every odd number of generators, including one, in every characteristic. -/
theorem odd_sharp (k : Type) [Field k] (t : ℕ) :
    let A := wedge k (2*t+1) t
    LinearIndependent k A ∧ ncRank (fun j => (A j).mulVecLin) = (2*t+1).choose t ∧
    (2*t+1+1) * ncRank (fun j => (A j).mulVecLin) = 2 * (2*t+1) * genericRank A := by
  intro A
  let T := fun j => (A j).mulVecLin
  have full : ncRank T = (2*t+1).choose t := by
    have cap : ncRank T ≤ finrank k (Level (2*t+1) t → k) :=
      (ncRank_min _).2 ⟨⊥,⊥,fun _ => by simp,by simp⟩
    obtain ⟨U,B,sub,eq⟩ := (ncRank_min T).1
    have le : finrank k U ≤ finrank k B + 0 := wedge_price k t 0 U B sub
    rw [finrank_pi,level_size] at cap eq
    omega
  refine ⟨independent k (by omega),full,le_antisymm ?_ ?_⟩
  · simpa using generic_rank_ratio A
  have lo := rank_bound (k := k) (0 : Fin (2*t+1)) t
  rw [Nat.add_sub_cancel] at lo
  have eq := Nat.add_one_mul_choose_eq (2*t) t
  rw [← Nat.choose_symm (show t+1 ≤ 2*t+1 by omega), show 2*t+1-(t+1) = t by omega] at eq
  change 2 * (2*t+1) * genericRank A ≤ (2*t+1+1) * ncRank T
  rw [full]
  nlinarith [Nat.mul_le_mul_left (2 * (2*t+1)) lo]

#check odd_sharp
#print axioms odd_sharp
end SliceCore.Block.JointKernel.Clique
