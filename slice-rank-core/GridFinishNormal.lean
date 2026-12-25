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

section Normal
variable {G : System (univ : Finset (Fin m)) (Fin n) K t} {e : Positions m n ≃ J}
  {z : Positions m n}

private theorem last_nonpivot (f : Table (Fin m) (Fin n) K)
    (zero : ∀ v ∈ G.space, (∑ x, f x * v x) = 0) (x) (hx : f x ≠ 0) :
    ∃ y, f y ≠ 0 ∧ e x ≤ e y ∧ y ∉ pivots G e := by
  let L := univ.filter fun i => f i ≠ 0
  obtain ⟨y,hy,last⟩ := exists_max_image L e ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have ne := (mem_filter.mp hy).2
  refine ⟨y,ne,last x (mem_filter.mpr ⟨mem_univ _,hx⟩),fun old => ?_⟩
  obtain ⟨v,hv,hit,early⟩ := pivot_iff.mp old
  have eq := zero v hv
  rw [sum_eq_single_of_mem y (mem_univ _)] at eq
  · exact mul_ne_zero ne hit eq
  · intro a _ ha
    by_cases h : f a = 0
    · rw [h,zero_mul]
    rw [early a (lt_of_le_of_ne (last _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      (fun e' => ha (e.injective e'))),mul_zero]

/-- No minimality or downset assumption on the designated nonpivot. -/
theorem normal_at (miss : z ∉ pivots G e) :
    ∃! f : Table (Fin m) (Fin n) K, f z = 1 ∧
      (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧
      ∀ x, f x ≠ 0 → x = z ∨ x ∈ pivots G e ∧ e x < e z := by
  let w : Table (Fin m) (Fin n) K := Pi.single z 1
  let A := G.pencil w (on_univ _)
  have fail : w ∉ G.space := by
    intro hw
    exact miss (pivot_iff.mpr ⟨w,hw,by simp [w],fun x h =>
      Pi.single_eq_of_ne (fun eq => h.ne (congrArg e eq)) _⟩)
  obtain ⟨f,_,supp,zero,one⟩ := separator A e (W:=G.space)
    (by unfold A; rw [pencil_space]; exact le_sup_left) (pencil_proper G w) w
    (by unfold A; rw [pencil_space]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) fail
  have piv : pivots A e = insert z (pivots G e) := point_pivots miss
  rw [piv] at supp
  have norm : f z = 1 := by simpa [w,Pi.single_apply] using one
  refine ⟨f,⟨norm,zero,?_⟩,?_⟩
  · intro x hx
    by_cases eq : x = z
    · exact Or.inl eq
    obtain ⟨y,hy,le,ny⟩ := last_nonpivot (e:=e) f zero x hx
    obtain rfl := (Set.mem_insert_iff.mp (supp y hy)).resolve_right ny
    exact Or.inr ⟨(Set.mem_insert_iff.mp (supp x hx)).resolve_left eq,
      lt_of_le_of_ne le (fun p => eq (e.injective p))⟩
  · rintro g ⟨gz,vanish,support⟩
    have ann (v) (hv : v ∈ G.space) : (∑ x, (g - f) x * v x) = 0 := by
      simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,vanish v hv,zero v hv,sub_self]
    funext x
    by_contra hx
    obtain ⟨y,hy,_,ny⟩ := last_nonpivot (e:=e) (g-f) ann x (sub_ne_zero.mpr hx)
    by_cases eq : y = z
    · exact hy (by simp [eq,gz,norm])
    have fy : f y = 0 := by
      by_contra h
      exact ny ((Set.mem_insert_iff.mp (supp y h)).resolve_left eq)
    have gy : g y = 0 := by
      by_contra h
      exact ny ((support y h).resolve_left eq).1
    exact hy (by simp [gy,fy])

/-- An arbitrary failed target adds precisely one pivot. The separating
functional on the enlarged pivot set must use this new coordinate. -/
theorem fresh_separator (G : System (univ : Finset (Fin m)) (Fin n) K t)
    (e : Positions m n ≃ J) (T : Table (Fin m) (Fin n) K) (fail : T ∉ G.space) :
    let A := G.pencil T (on_univ T)
    ∃ z, (∀ x, x ∈ pivots A e ∧ x ∉ pivots G e ↔ x = z) ∧
      ∃ f, KillsProper A f ∧ (∀ x, f x ≠ 0 → x ∈ pivots A e) ∧
        (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧ (∑ x, f x * T x) = 1 ∧ f z ≠ 0 := by
  intro A
  obtain ⟨f,kill,supp,zero,one⟩ := separator A e (W:=G.space)
    (by unfold A; rw [pencil_space]; exact le_sup_left) (pencil_proper G T) T
    (by unfold A; rw [pencil_space]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) fail
  have nonzero : ∃ x, f x ≠ 0 := by
    by_contra! none
    simp [none] at one
  obtain ⟨x,hx⟩ := nonzero
  obtain ⟨z,hz,_,miss⟩ := last_nonpivot (e:=e) f zero x hx
  have first (a b) (ha : a ∈ pivots A e ∧ a ∉ pivots G e)
      (hb : b ∈ pivots A e ∧ b ∉ pivots G e) (lt : e a < e b) : False := by
    obtain ⟨u,hu,hit,early⟩ := pivot_iff.mp ha.1
    obtain ⟨v,hv,other,before⟩ := pivot_iff.mp hb.1
    unfold A at hu hv
    rw [pencil_space] at hu hv
    obtain ⟨r,hr,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨s,hs,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hd : d ≠ 0 := by
      rintro rfl
      simp only [zero_smul,add_zero] at other before
      exact hb.2 (pivot_iff.mpr ⟨s,hs,other,before⟩)
    apply ha.2
    apply pivot_iff.mpr
    refine ⟨d • (r + c • T) - c • (s + d • T),?_,?_,?_⟩
    · rw [smul_add,smul_add,smul_comm d c,add_sub_add_right_eq_sub]
      exact G.space.sub_mem (G.space.smul_mem _ hr) (G.space.smul_mem _ hs)
    · rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,before a lt,smul_zero,sub_zero]
      exact mul_ne_zero hd hit
    · intro i hi
      rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,early i hi,before i (hi.trans lt),
        smul_zero,smul_zero,sub_zero]
  have fresh : z ∈ pivots A e ∧ z ∉ pivots G e := ⟨supp z hz,miss⟩
  refine ⟨z,fun a => ⟨fun ha => ?_,fun eq => eq.symm ▸ fresh⟩,f,kill,supp,zero,one,hz⟩
  exact e.injective (le_antisymm (not_lt.mp (first z a fresh ha)) (not_lt.mp (first a z ha fresh)))

#check fresh_separator
#print axioms fresh_separator
#check normal_at
#print axioms normal_at
end Normal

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
  obtain ⟨f,⟨one,zero,support⟩,_⟩ := normal_at miss
  have supp (x) (hx : f x ≠ 0) : x ∈ pivots A e := by
    rw [piv,Set.mem_insert_iff]
    exact (support x hx).imp_right And.left
  have kill : KillsProper A f := fun j hj u hu => zero _ (pencil_proper G w j hj u hu)
  obtain ⟨box,rank⟩ := finish_four (G:=A) (e:=e) (by omega : 0 < q) size
    (pencil_fixed (by decide) fixed w) smaller kill supp
  refine ⟨z,inside,miss,f,one,zero,?_,?_⟩
  · intro x hx
    refine ⟨?_,box x hx,support x hx⟩
    exact Set.insert_subset_iff.mpr ⟨inside,sub⟩ (piv ▸ supp x hx)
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
