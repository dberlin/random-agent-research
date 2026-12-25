module

public import GridTestCosts

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset Module FullPair.GridRanks

variable {n t q c : ℕ} {K J Z : Type} [Field K] [Fintype J] [LinearOrder J] [Fintype Z]
  {G : System (univ : Finset (Fin 4)) (Fin n) K t} {e : Positions 4 n ≃ J}
  {σ : Equiv.Perm (Fin 4)}

/-- The same local subspace controls all upper slices with both high indices
at least `c`. In a downset this is exactly support on the diagonal pivot slice. -/
def space (G : System (univ : Finset (Fin 4)) (Fin n) K t) (e : Positions 4 n ≃ J)
    (σ : Equiv.Perm (Fin 4)) (h : q ≤ n) (c : ℕ) : Submodule K (Fin q → Fin q → K) where
  carrier := {M | localAt G σ h M ∧ ∀ x y, M x y ≠ 0 → ∃ i j : Fin n,
    c ≤ i.val+1 ∧ c ≤ j.val+1 ∧ pt σ (Fin.castLE h x) (Fin.castLE h y) i j ∈ pivots G e}
  zero_mem' := by simp [localAt]
  add_mem' := by
    rintro A B ⟨ha,sa⟩ ⟨hb,sb⟩
    constructor
    · intro l hc hd i j
      simp only [Pi.add_apply,add_mul,sum_add_distrib,ha l hc hd i j,hb l hc hd i j,add_zero]
    · intro x y nz
      by_cases hx : A x y = 0
      · exact sb x y (by simpa [hx] using nz)
      exact sa x y hx
  smul_mem' := by
    rintro r M ⟨hm,sm⟩
    constructor
    · intro l hc hd i j
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hm l hc hd i j,mul_zero]
    · intro x y nz
      exact sm x y (fun eq => nz (by simp [eq]))

omit [Fintype Z] in
theorem supported {h : q ≤ n} (hc : q < c) (M : Z → Fin q → Fin q → K)
    (mem : ∀ z, M z ∈ space G e σ h c) : Supported (grid (pivots G e) σ q) M := by
  intro z x y nz
  obtain ⟨i,j,hi,hj,p⟩ := (mem z).2 x y nz
  exact mem_grid (q := q) (by omega) (by omega) p

private abbrev Key (q c : ℕ) := (Fin q × Fin q) × Fin c × Fin c

private def put (σ : Equiv.Perm (Fin 4)) (h : q ≤ n) (hc : c ≤ n) (v : Key q c) :=
  pt σ (Fin.castLE h v.1.1) (Fin.castLE h v.1.2) (Fin.castLE hc v.2.1) (Fin.castLE hc v.2.2)

private theorem put_inj (σ : Equiv.Perm (Fin 4)) (h : q ≤ n) (hc : c ≤ n) :
    Function.Injective (put σ h hc) := by
  intro u v eq
  have hit (a : Fin 4) := congrFun eq (σ a)
  simp only [put,pt_at] at hit
  exact Prod.ext (Prod.ext (Fin.castLE_injective h (hit 0)) (Fin.castLE_injective h (hit 1)))
    (Prod.ext (Fin.castLE_injective hc (hit 2)) (Fin.castLE_injective hc (hit 3)))

/-- Interpolate a coordinate delta by a sum of actual generator terms. -/
private theorem delta (σ : Equiv.Perm (Fin 4)) (h : q ≤ n) (hc : c ≤ n) (v : Key q c) :
    ∃ w : Fin t → Table (Fin 4) (Fin n) K, (∀ l, On (G.D l) (w l)) ∧
      ∀ u, put σ h hc u ∈ pivots G e →
        (∑ l, (G.g l * w l) (put σ h hc u)) = if u = v then 1 else 0 := by
  obtain ⟨g,hg⟩ := pivotRestriction_surjective (reading e) G.space
    (fun j => if e.symm j.val = put σ h hc v then 1 else 0)
  obtain ⟨w,hw,repr⟩ := (G.mem _).mp g.property
  refine ⟨w,hw,fun u hu => ?_⟩
  have hit := congrFun hg ⟨e (put σ h hc u),hu⟩
  change g.val (e.symm (e (put σ h hc u))) =
    if e.symm (e (put σ h hc u)) = put σ h hc v then 1 else 0 at hit
  simpa only [Equiv.symm_apply_apply,(put_inj σ h hc).eq_iff,repr,Finset.sum_apply] using hit

private theorem independent {d : ℕ} (idx : Key q c ≃ Fin d)
    (M : Z → Fin q → Fin q → K) (li : LinearIndependent K M)
    (R : Fin t → Test Z c → Fin d → K)
    (eval : ∀ s v, (∑ l, R l s (idx v)) = if s.2 = v.2 then M s.1 v.1.1 v.1.2 else 0) :
    LinearIndependent K (fun s l => R l s) := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro a ha s
  suffices ∀ z, a (z,s.2) = 0 from this s.1
  apply li
  funext x y
  let v : Key q c := ((x,y),s.2)
  have zero (l : Fin t) : (∑ u, a u * R l u (idx v)) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
      congrFun (congrFun ha l) (idx v)
  have tot : (∑ l, ∑ u, a u * R l u (idx v)) = 0 := sum_eq_zero fun l _ => zero l
  rw [sum_comm] at tot
  simp only [← mul_sum,eval] at tot
  rw [Fintype.sum_prod_type] at tot
  simpa [v,mul_ite,Finset.sum_apply] using tot

/-- The local basis times all pairs of prefix coordinates gives independent
readings on the original generated space, not on an abstract direct sum. -/
theorem tested {h : q ≤ n} (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Joint.Down positionIndex (pivots G e)) (M : Z → Fin q → Fin q → K)
    (mem : ∀ z, M z ∈ space G e σ h c) (li : LinearIndependent K M) :
    FullPair.GridRanks.Tested q c M := by
  refine ⟨li,?_⟩
  by_cases hc : c ≤ n
  · let idx := Fintype.equivFin (Key q c)
    choose w hw hit using fun k => delta (G := G) (e := e) σ h hc (idx.symm k)
    let R := fun l => readings σ h hc M (G.g l) (fun k => w k l)
    have cost (l) : Contribution M (R l) := contribution fixed h hc M (fun z => (mem z).1)
      l _ (fun k => hw k l)
    have ind : LinearIndependent K (fun s l => R l s) := by
      apply independent idx M li R
      intro s v
      unfold R readings slice
      rw [sum_comm]
      have inner (x y : Fin q) : (∑ l, M s.1 x y * (G.g l * w (idx v) l)
          (put σ h hc ((x,y),s.2))) = M s.1 x y * (if ((x,y),s.2) = v then 1 else 0) := by
        by_cases nz : M s.1 x y = 0
        · simp [nz]
        obtain ⟨i,j,hi,hj,hp⟩ := (mem s.1).2 x y nz
        have p : put σ h hc ((x,y),s.2) ∈ pivots G e := lower down hp le_rfl le_rfl
          (Nat.le_of_lt_succ (s.2.1.isLt.trans_le hi)) (Nat.le_of_lt_succ (s.2.2.isLt.trans_le hj))
        rw [← mul_sum,hit _ _ p,idx.symm_apply_apply]
      refine Eq.trans (b := ∑ x, ∑ y, M s.1 x y * (if ((x,y),s.2) = v then 1 else 0)) ?_ ?_
      · refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => inner x y
      · obtain ⟨⟨a,b⟩,p⟩ := v
        by_cases eq : s.2 = p <;> simp [eq,mul_ite,ite_and]
    let R' := fun l : Fin q => if hl : l.val < t then R ⟨l.val,hl⟩ else 0
    refine ⟨_,R',fun l => ?_,?_⟩
    · unfold R'
      split
      · exact cost _
      · exact Or.inl rfl
    · rw [Fintype.linearIndependent_iff] at ind ⊢
      intro a ha
      apply ind a
      funext l
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,R',Fin.val_castLE,
        dite_eq_left l.isLt,Fin.eta] using congrFun ha (Fin.castLE size l)
  · have empty (z : Z) : False := by
      obtain ⟨x,hx⟩ := Function.ne_iff.mp (li.ne_zero z)
      obtain ⟨y,hy⟩ := Function.ne_iff.mp hx
      obtain ⟨i,_,hi,_⟩ := (mem z).2 x y hy
      omega
    exact ⟨0,0,fun _ => Or.inl rfl,Fintype.linearIndependent_iff.mpr
      (fun _ _ s => (empty s.1).elim)⟩

#check tested
#print axioms tested
end SliceCore.Block.Joint.GridTest
