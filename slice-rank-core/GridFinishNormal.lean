module

public import GridFinish

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset

variable {m n t q : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]

private theorem pivot_iff {G : System (univ : Finset (Fin m)) (Fin n) K t}
    {e : Positions m n ≃ J} {x : Positions m n} :
    x ∈ pivots G e ↔ ∃ v ∈ G.space, v x ≠ 0 ∧ ∀ y, e y < e x → v y = 0 := by
  change e x ∈ probePivots (reading e) G.space ↔ _
  rw [mem_probePivots]
  constructor
  · rintro ⟨v,ne,earlier⟩
    refine ⟨v.val,v.property,?_,fun y h => ?_⟩
    · simpa [reading] using ne
    · simpa [reading] using earlier (e y) h
  · rintro ⟨v,hv,ne,earlier⟩
    exact ⟨⟨v,hv⟩,by simpa [reading] using ne,fun i h => earlier (e.symm i) (by simpa using h)⟩

/-- Adjoining a point mass at a nonpivot creates exactly that pivot. -/
theorem point_pivots {G : System (univ : Finset (Fin m)) (Fin n) K t}
    {e : Positions m n ≃ J} {z : Positions m n} (miss : z ∉ pivots G e) :
    pivots (G.pencil (Pi.single z 1) (on_univ _)) e = insert z (pivots G e) := by
  ext x
  rw [pivot_iff,pencil_space,Set.mem_insert_iff,pivot_iff]
  constructor
  · rintro ⟨u,hu,hx,first⟩
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have same (y : Positions m n) (hy : y ≠ z) :
        (v + c • (Pi.single z 1 : Table (Fin m) (Fin n) K)) y = v y := by
      simp [Pi.single_eq_of_ne hy]
    by_cases eq : x = z
    · exact Or.inl eq
    refine Or.inr ⟨v,hv,by rwa [same _ eq] at hx,?_⟩
    intro y lt
    by_cases hy : y = z
    · subst y
      by_contra ne
      refine miss (pivot_iff.mpr ⟨v,hv,ne,fun a h => ?_⟩)
      rw [← same a (fun e => h.ne (congrArg _ e))]
      exact first _ (h.trans lt)
    rw [← same y hy]
    exact first y lt
  · rintro (rfl | ⟨v,hv,hx,first⟩)
    · refine ⟨_,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)),
        by simp,fun y h => Pi.single_eq_of_ne (fun eq => h.ne (congrArg _ eq)) _⟩
    · exact ⟨v,Submodule.mem_sup_left hv,hx,first⟩

variable {G : System (univ : Finset (Fin 4)) (Fin n) K t} {e : Positions 4 n ≃ J}

/-- A larger downward set of available readings contains a triangular
normal relation, with no rank or admissibility hypothesis on the new
point. This is the local form of the four-axis step: use a minimal
missing point, not an arbitrary point of the larger downset. -/
theorem boundary_normal (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) {H : Set (Positions 4 n)}
    (lower : Down positionIndex H) (sub : pivots G e ⊆ H) (extra : ∃ z ∈ H, z ∉ pivots G e) :
    ∃ z ∈ H, z ∉ pivots G e ∧ ∃ f : Table (Fin 4) (Fin n) K,
      f z = 1 ∧ (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧
      (∀ x, f x ≠ 0 → x ∈ H ∧ Box q x ∧ (x = z ∨ x ∈ pivots G e ∧ e x < e z)) ∧
      ∀ S : Finset (Fin 4), (fullCut f S).rank ≤ 74*q*q := by
  let D := univ.filter fun x => x ∈ H ∧ x ∉ pivots G e
  obtain ⟨u,hu,nu⟩ := extra
  obtain ⟨z,hz,minimal⟩ := exists_minimal (s:=D) ⟨u,mem_filter.mpr ⟨mem_univ _,hu,nu⟩⟩
  obtain ⟨inside,miss⟩ := (mem_filter.mp hz).2
  let w : Table (Fin 4) (Fin n) K := Pi.single z 1
  let A := G.pencil w (on_univ _)
  have piv : pivots A e = insert z (pivots G e) := point_pivots miss
  have smaller : Down positionIndex (pivots A e) := by
    rw [piv]
    rintro x (rfl | hx) y le
    · by_cases hy : y ∈ pivots G e
      · exact Or.inr hy
      have mem : y ∈ D := mem_filter.mpr ⟨mem_univ _,lower _ inside y le,hy⟩
      have lt : y ≤ x := fun a => Nat.le_of_succ_le_succ (le a)
      exact Or.inl (le_antisymm lt (minimal mem lt))
    · exact Or.inr (down _ hx _ le)
  have fail : w ∉ G.space := by
    intro hw
    exact miss (pivot_iff.mpr ⟨w,hw,by simp [w],fun x h =>
      Pi.single_eq_of_ne (fun eq => h.ne (congrArg e eq)) _⟩)
  obtain ⟨f,kill,supp,zero,one⟩ := separator A e (W:=G.space)
    (by unfold A; rw [pencil_space]; exact le_sup_left) (pencil_proper G w) w
    (by unfold A; rw [pencil_space]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) fail
  obtain ⟨box,rank⟩ := finish_four (G:=A) (e:=e) (by omega : 0 < q) size
    (pencil_fixed (by decide) fixed w) smaller kill supp
  rw [piv] at supp
  have earlier (x) (hx : f x ≠ 0) : e x ≤ e z := by
    by_contra! late
    let L := univ.filter fun i => f i ≠ 0
    obtain ⟨y,hy,last⟩ := exists_max_image L e ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have yz := late.trans_le (last x (mem_filter.mpr ⟨mem_univ _,hx⟩))
    have ne := (mem_filter.mp hy).2
    have old := (Set.mem_insert_iff.mp (supp y ne)).resolve_left (fun h => yz.ne (congrArg e h.symm))
    obtain ⟨v,hv,hit,early⟩ := pivot_iff.mp old
    have eq := zero v hv
    rw [sum_eq_single_of_mem y (mem_univ _)] at eq
    · exact mul_ne_zero ne hit eq
    · intro a _ ha
      by_cases h : f a = 0
      · rw [h,zero_mul]
      rw [early a (lt_of_le_of_ne (last _ (mem_filter.mpr ⟨mem_univ _,h⟩)) (fun e' => ha (e.injective e'))),mul_zero]
  refine ⟨z,inside,miss,f,?_,zero,?_,?_⟩
  · simpa [w,Pi.single_apply] using one
  · intro x hx
    have h := supp x hx
    refine ⟨Set.insert_subset_iff.mpr ⟨inside,sub⟩ h,box x hx,?_⟩
    by_cases eq : x = z
    · exact Or.inl eq
    exact Or.inr ⟨(Set.mem_insert_iff.mp h).resolve_left eq,
      lt_of_le_of_ne (earlier x hx) (fun p => eq (e.injective p))⟩
  · intro S
    refine (rank S).trans ?_
    split
    · exact le_rfl
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- The `B₅` step in Theorem 16. On each of the fifth-axis levels the
local system may be used independently. Each remaining generator fixes
the fifth axis and shares a multiplier across its levels. Interpolation
on a strict downset enlargement forces at most `74 q³` levels. -/
theorem fifth_height {Y R : Type} [Fintype Y] [Fintype R]
    (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) {H : Set (Positions 4 n)}
    (lower : Down positionIndex H) (sub : pivots G e ⊆ H) (extra : ∃ z ∈ H, z ∉ pivots G e)
    (D : R → Finset (Fin 4)) (V : R → Y → Table (Fin 4) (Fin n) K)
    (count : Fintype.card R ≤ q) (dep : ∀ j y, On (D j)ᶜ (V j y))
    (interp : ∀ w : Y → Positions 4 n → K, ∃ (u : Y → G.space) (v : R → Table (Fin 4) (Fin n) K),
      (∀ j, On (D j) (v j)) ∧ ∀ y, ∀ x ∈ H, (u y).val x + ∑ j, V j y x * v j x = w y x) :
    Fintype.card Y ≤ 74*q^3 := by
  obtain ⟨z,_,_,f,one,zero,supp,rank⟩ := boundary_normal size fixed down lower sub extra
  let b := Module.finBasis K G.space
  let A := Matrix.of fun x i => (b i).val x
  let T := Matrix.of fun x (_ : Unit) => f x
  let X := fun _ : Fin 4 => Fin n
  let E j := Equiv.piEquivPiSubtypeProd (fun a => a ∈ D j) X
  let C (j : R) : Crossing K (Positions 4 n) Y :=
    { R := Outside X (D j)
      S := Low X (D j)
      B := Unit
      join := (Equiv.prodComm _ _).trans (E j).symm
      setting := fun _ => ()
      weight := fun y r => V j y ((E j).symm ((fun a => z a),r)) }
  have sep : Joint.Separates (fun _ x => x ∈ H) A C := by
    apply separates_of_interpolation
    intro w
    obtain ⟨u,v,hv,eq⟩ := interp w
    refine ⟨fun y i => b.repr (u y) i,fun j _ s => v j ((E j).symm (s,fun a => z a)),?_⟩
    intro y x hx
    rw [generated,← eq y x hx]
    congr 1
    · let L : G.space →ₗ[K] K := (LinearMap.proj x).comp G.space.subtype
      have h := congrArg L (b.sum_repr (u y))
      rw [map_sum] at h
      exact (sum_congr rfl fun i _ => (mul_comm _ _).trans (map_smul L _ (b i)).symm).trans h
    · refine sum_congr rfl fun j _ => ?_
      change V j y ((E j).symm (fun a => z a, (E j x).2)) *
        v j ((E j).symm ((E j x).1, fun a => z a)) = _
      refine congrArg₂ (· * ·) (dep j y _ _ ?_) (hv j _ _ ?_)
      · intro a ha
        simp [E,mem_compl.mp ha]
      · intro a ha
        simp [E,ha]
  have pos : 0 < T.rank := by
    by_contra! h
    have zeroRank : T.rank = 0 := Nat.eq_zero_of_le_zero h
    rw [Matrix.rank_eq_finrank_span_cols] at zeroRank
    have mem : T.col () ∈ Submodule.span K (Set.range T.col) := Submodule.subset_span ⟨_,rfl⟩
    rw [Submodule.finrank_eq_zero.mp zeroRank,Submodule.mem_bot] at mem
    exact one_ne_zero (one.symm.trans (congrFun mem z))
  have kill (i : Unit) : A.transpose.mulVecLin (T.col i) = 0 := by
    funext l
    change (∑ x, (b l).val x * f x) = 0
    simpa only [mul_comm] using zero _ (b l).property
  have bill := test_charge T _ A C sep (fun _ _ x h => not_ne_iff.mp fun ne => h (supp x ne).1) kill
  refine ((Nat.le_mul_of_pos_right _ pos).trans bill).trans ?_
  have small (j : R) : Fintype.card (C j).B * ((C j).joint T).rank ≤ 74*q*q := by
    change Fintype.card Unit * _ ≤ _
    rw [Fintype.card_unit,one_mul]
    let M := cutMatrix (fun a => a ∈ D j) f
    have h : M.rank ≤ 74*q*q := by
      have law := fullCut_rank (X:=X) f (fun a => a ∈ D j)
      rw [show univ.filter (fun a => a ∈ D j) = D j by ext; simp] at law
      exact law.ge.trans (rank _)
    exact (M.rank_submatrix_le id (Prod.fst : Outside X (D j) × Unit → _)).trans h
  refine (sum_le_sum (s:=univ) fun j _ => small j).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ count).trans (le_of_eq (by ring))

#check fifth_height
#print axioms fifth_height
#check point_pivots
#print axioms point_pivots
#check boundary_normal
#print axioms boundary_normal
end SliceCore.Block.Joint.GridTest
