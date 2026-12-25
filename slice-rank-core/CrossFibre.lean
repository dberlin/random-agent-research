module
public import CrossBasis
public import CrossCount
public import CrossHeight
public import CornerLocateOpen

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Finset Module Block Block.TensorBasis
variable {K I : Type} [Field K] [Fintype I] [LinearOrder I] {m n p : ℕ}

abbrev Low (m r : ℕ) := { i : Fin m // i.val < r }

def level (k : Fin p) (x : Low m k.val × Low n k.val) : Grid m n p := (x.1.val,x.2.val,k)

def Priority (e : Grid m n p ≃ I) : Prop := ∀ u v : Grid m n p,
  4^u.1.val + 4^u.2.1.val + 4^u.2.2.val < (4:ℕ)^v.1.val + 4^v.2.1.val + 4^v.2.2.val → e u < e v

private theorem scale {a b : ℕ} (h : a < b) : 4 * 4^a ≤ (4:ℕ)^b := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

variable {e : Grid m n p ≃ I} {V : Submodule K (Grid m n p → K)} {k : Fin p}

omit [Fintype I] in
theorem before (order : Priority e) (x y : Low m k.val × Low n k.val)
    {r : Fin p} (lt : r < k) : e (x.1.val,x.2.val,r) < e (level k y) := by
  apply order
  simp only [level]
  have h := scale (show r.val < k.val from lt)
  have a := scale x.1.property
  have b := scale x.2.property
  have pos : 0 < (4:ℕ)^k.val := by positivity
  have yp : 0 < (4:ℕ)^y.1.val.val := by positivity
  have yq : 0 < (4:ℕ)^y.2.val.val := by positivity
  omega

/-- A local generator times the level indicator is an augmented tensor. Its
first nonzero cell in the low square is a pivot even on the untrimmed grid. -/
theorem local_pivot (order : Priority e) (M : Fin m → Fin n → K)
    (mem : (fun t : Grid m n p => if t.2.2 = k then M t.1 t.2.1 else 0) ∈ V)
    (nz : ∃ x : Low m k.val × Low n k.val, M x.1.val x.2.val ≠ 0) :
    ∃ x : Low m k.val × Low n k.val, M x.1.val x.2.val ≠ 0 ∧ level k x ∈ Leads e V := by
  let s := univ.filter fun x : Low m k.val × Low n k.val => M x.1.val x.2.val ≠ 0
  obtain ⟨u,hu⟩ := nz
  obtain ⟨x,hx,hmin⟩ := exists_min_image s (fun x => e (level k x))
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hit := (mem_filter.mp hx).2
  refine ⟨x,hit,mem_probePivots.mpr ⟨⟨_,mem⟩,?_,?_⟩⟩
  · simpa [level] using hit
  intro j lt
  obtain ⟨⟨u,v,r⟩,rfl⟩ := e.surjective j
  simp only [LinearMap.proj_apply,Equiv.symm_apply_apply]
  split_ifs with hr
  · subst r
    have small : u.val < k.val ∧ v.val < k.val := by
      by_contra! bad
      apply lt.not_ge
      apply le_of_lt
      apply order
      simp only [level]
      have a := scale x.1.property
      have b := scale x.2.property
      have pos : 0 < (4:ℕ)^k.val := by positivity
      rcases lt_or_ge u.val k.val with h|h
      · have := Nat.pow_le_pow_right (n := 4) (by decide) (bad h)
        have : 0 < (4:ℕ)^u.val := by positivity
        omega
      · have := Nat.pow_le_pow_right (n := 4) (by decide) h
        have : 0 < (4:ℕ)^v.val := by positivity
        omega
    by_contra ne
    exact lt.not_ge (hmin (⟨u,small.1⟩,⟨v,small.2⟩) (mem_filter.mpr ⟨mem_univ _,ne⟩))
  · rfl

/-- The last nonzero coefficient of the functional on this level supplies
a pivot whose earlier levels vanish on the entire low square. -/
theorem corner (order : Priority e) (f : Low m k.val × Low n k.val → K)
    (supp : ∀ x, f x ≠ 0 → level k x ∈ Leads e V) (nz : ∃ x, f x ≠ 0) :
    ∃ T ∈ V, (∑ x, f x * T (level k x)) ≠ 0 ∧
      ∀ r : Fin p, r < k → ∀ x : Low m k.val × Low n k.val, T (x.1.val,x.2.val,r) = 0 := by
  let s := univ.filter fun x => f x ≠ 0
  obtain ⟨u,hu⟩ := nz
  obtain ⟨x,hx,hmax⟩ := exists_max_image s (fun x => e (level k x))
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hit := (mem_filter.mp hx).2
  obtain ⟨T,hT,hzero⟩ := mem_probePivots.mp (supp x hit)
  have zero (t) (lt : e t < e (level k x)) : T.val t = 0 := by simpa using hzero (e t) lt
  refine ⟨T,T.property,?_,fun r hr y => zero _ (before order y x hr)⟩
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · exact mul_ne_zero hit (by simpa using hT)
  intro y _ ny
  by_cases h : f y = 0
  · rw [h,zero_mul]
  apply mul_eq_zero_of_right
  apply zero
  refine lt_of_le_of_ne (hmax y (mem_filter.mpr ⟨mem_univ _,h⟩)) fun he => ny ?_
  have eq := e.injective he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg (fun t => t.2.1) eq))

#check local_pivot
#print axioms local_pivot
#check corner
#print axioms corner
end SliceCore.Corner.Cross
