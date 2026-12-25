module
public import CrossLift

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Finset Module Block Block.TensorBasis
variable {K I : Type} [Field K] [Fintype I] [LinearOrder I] {m n p d h₁ h₂ g q : ℕ}
  {e : Grid m n p ≃ I} {V : Submodule K (Grid m n p → K)} {k : Fin p}
  {J : Finset (Fin m × Fin n)}

def clip {b : ℕ} (x : Low m b) (w : ℕ) (i : Fin w) : Low m b :=
  if h : i.val < m ∧ i.val < b then ⟨⟨i.val,h.1⟩,h.2⟩ else x

theorem in_clip {b w : ℕ} (x y : Low m b) (lt : y.val.val < w) :
    y ∈ Set.range (clip x w) := by
  refine ⟨⟨y.val.val,lt⟩,?_⟩
  simp [clip,y.val.isLt,y.property]

/-- Every occupied low coordinate of a tall fibre is strictly below its height.
The pair interpolation bound is used on a truncated rectangle, not on a
possibly longer row of the fibre. -/
theorem low {P : Fin d → Fin m → Fin n → K}
    {Q : Fin h₁ → Fin m → Fin (k.val+1) → K} {R : Fin h₂ → Fin n → Fin (k.val+1) → K}
    {G : Fin g → Fin m → Fin n → Fin (k.val+1) → K}
    (tr : Interpolates J P Q R G) (down : IsLowerSet (J : Set (Fin m × Fin n)))
    (small : d+(h₁+h₂)+g ≤ k.val) {x : Fin m} {y : Fin n} (hit : (x,y) ∈ J) :
    x.val < k.val ∧ y.val < k.val := by
  constructor
  · by_contra! big
    let i : Fin m := ⟨k.val,by omega⟩
    let j : Fin n := ⟨0,Nat.zero_lt_of_lt y.isLt⟩
    have b := tr.pair (x := i) (y := j) (by simp [i]) (by simp [j]) (fun u v hu hv =>
      down (show (u,v) ≤ (x,y) from ⟨hu.trans big,hv.trans (Nat.zero_le _)⟩) hit)
    simp [i,j] at b
    omega
  · by_contra! big
    let i : Fin m := ⟨0,Nat.zero_lt_of_lt x.isLt⟩
    let j : Fin n := ⟨k.val,by omega⟩
    have b := tr.pair (x := i) (y := j) (by simp [i]) (by simp [j]) (fun u v hu hv =>
      down (show (u,v) ≤ (x,y) from ⟨hu.trans (Nat.zero_le _),hv.trans big⟩) hit)
    simp [i,j] at b
    omega

def masked (k : Fin p) (P : Fin d → Fin m → Fin n → K) (l : Fin d)
    (i : Low m k.val) (j : Low n k.val) := P l i.val j.val

/-- Local matrices lift to pure tensors on the distinguished level. A
nonzero restriction then has a pivot in the cross, by priority. -/
theorem detects (order : Priority e) (P : Fin d → Fin m → Fin n → K)
    (local_mem : ∀ l, (fun t : Grid m n p => if t.2.2 = k then P l t.1 t.2.1 else 0) ∈ V)
    (mem : ∀ i j, (i,j) ∈ J ↔ (i,j,k) ∈ Leads e V)
    (down : IsLowerSet (J : Set (Fin m × Fin n)))
    (x : Low m k.val) (y : Low n k.val) (hit : (x.val,y.val) ∈ J)
    (M : Low m k.val → Low n k.val → K) (h : M ∈ Submodule.span K (Set.range (masked k P)))
    (rows : ∀ i j, M (clip x (width J.card x.val.val y.val.val) i) j = 0)
    (cols : ∀ i j, M i (clip y (width J.card x.val.val y.val.val) j) = 0) : M = 0 := by
  have lift : ∃ N : Fin m → Fin n → K, (∀ i j, M i j = N i.val j.val) ∧
      (fun t : Grid m n p => if t.2.2 = k then N t.1 t.2.1 else 0) ∈ V := by
    clear rows cols
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨l,rfl⟩ := h; exact ⟨P l,fun _ _ => rfl,local_mem l⟩
    | zero => exact ⟨0,fun _ _ => rfl,by simp only [Pi.zero_apply,ite_self]; exact V.zero_mem⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨A,a,ha⟩ := ha
      obtain ⟨B,b,hb⟩ := hb
      refine ⟨A+B,fun i j => by simp [a,b],?_⟩
      convert V.add_mem ha hb using 1
      funext t
      simp [ite_add_ite]
    | smul c _ _ ih =>
      obtain ⟨A,a,ha⟩ := ih
      refine ⟨c • A,fun i j => by simp [a],?_⟩
      convert V.smul_mem c ha using 1
      funext t
      simp [mul_ite]
  obtain ⟨N,eq,hN⟩ := lift
  funext i j
  change M i j = 0
  by_contra ne
  obtain ⟨u,nz,lead⟩ := local_pivot order N hN ⟨(i,j),by rwa [← eq]⟩
  apply nz
  rw [← eq]
  rcases (cover hit down).2 _ ((mem _ _).mpr lead) with lt | lt
  · obtain ⟨r,hr⟩ := in_clip x u.1 lt
    exact hr ▸ rows r u.2
  · obtain ⟨r,hr⟩ := in_clip y u.2 lt
    exact hr ▸ cols u.1 r

#check low
#print axioms low
#check detects
#print axioms detects
end SliceCore.Corner.Cross
