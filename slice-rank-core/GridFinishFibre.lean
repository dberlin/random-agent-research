module

public import GridTestPair
public import JointCommon

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset

variable {m n t q H r : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin m)) (Fin n) K t} {e : Positions m n ≃ J}
  {f : Table (Fin m) (Fin n) K} {I : Finset (Fin m)}

def fill (I : Finset (Fin m)) (x y : Positions m n) : Positions m n :=
  fun a => if a ∈ I then y a else x a

def fibre (I : Finset (Fin m)) (x : Positions m n) (f : Table (Fin m) (Fin n) K) :
    Table (Fin m) (Fin n) K := fun y => f (fill I x y)

omit [Field K] in
theorem fibre_on (I : Finset (Fin m)) (x : Positions m n) (f : Table (Fin m) (Fin n) K) :
    On I (fibre I x f) := by
  intro y z eq
  apply congrArg f
  funext a
  by_cases h : a ∈ I <;> simp [fill,h,eq]

def Clean (P : Set (Positions m n)) (f : Table (Fin m) (Fin n) K)
    (I : Finset (Fin m)) (x : Positions m n) : Prop :=
  ∀ w, f w ≠ 0 → (∀ a ∉ I, w a = x a) → w ∈ P

theorem fibre_pivot {x y : Positions m n} (supp : Clean (pivots G e) f I x)
    (ne : fibre I x f y ≠ 0) :
    ∃ z ∈ pivots G e, (∀ a ∈ I, z a = y a) ∧ (∀ a ∉ I, z a = x a) :=
  ⟨_,supp _ ne (fun _ h => ite_eq_right h),fun _ h => ite_eq_left h,fun _ h => ite_eq_right h⟩

private theorem gap (a : Fin m) (v : Fin n) (i : ℕ) (hi : 0 < i)
    (le : i ≤ positionIndex a v) : ∃ w : Fin n, positionIndex a w = i := by
  unfold positionIndex at *
  exact ⟨⟨i-1,by omega⟩,Nat.sub_add_cancel hi⟩

private theorem one_column {Y : Type} {C : Crossing K (Low (fun _ => Fin n) I) Y}
    {S : Finset (Fin m)} (phys : Physical C S) (x : Positions m n) :
    (C.joint (Matrix.of fun u (_ : Unit) => f (stitch I u (fun a => x a)))).rank ≤
      (fullCut (fibre I x f) S).rank := by
  by_cases h : Nonempty (C.S × C.R)
  · obtain ⟨s₀,r₀⟩ := h
    let u := fun s => stitch I (C.join (r₀,s)) (fun a => x a)
    let v := fun p : C.R × Unit => stitch I (C.join (p.1,s₀)) (fun a => x a)
    have eq : C.joint (Matrix.of fun w (_ : Unit) => f (stitch I w (fun a => x a))) =
        (fullCut (fibre I x f) S).submatrix u v := by
      ext s ⟨r,_⟩
      change f _ = f _
      congr 1
      funext a
      by_cases ha : a ∈ I
      · simpa [fill,u,v,stitch,ha] using phys.2 r s r₀ s₀ ⟨a,ha⟩
      · simp [fill,stitch,ha]
    rw [eq]
    exact Matrix.rank_submatrix_le _ _ _
  have zero : C.joint (Matrix.of fun w (_ : Unit) => f (stitch I w (fun a => x a))) = 0 := by
    ext s p
    exact (h ⟨s,p.1⟩).elim
  rw [zero,Matrix.rank_zero]
  exact Nat.zero_le _

/-- A single nonzero fibre forces the initial complementary cube to cost
at least one test per point. Only cuts of this fibre, not joint cuts of
all upper slices, are needed. -/
theorem fibre_price (pos : 0 < H) (size : t ≤ q) (kill : KillsProper G f)
    (down : Down positionIndex (pivots G e)) (single : {w | f w ≠ 0 ∧ w ∉ pivots G e}.Subsingleton)
    (out : ∃ a, a ∉ I) (x : Positions m n) (ne : f x ≠ 0) (clean : Clean (pivots G e) f I x)
    (high : ∀ a ∉ I, H < positionIndex a (x a))
    (price : ∀ S ⊆ I, (fullCut (fibre I x f) S).rank ≤ r) : H < q * r := by
  let z : High positionIndex I H := ⟨fun a => x a,fun a => high _ a.property⟩
  obtain ⟨p⟩ := initial_exists gap out z
  obtain ⟨a,ha⟩ := out
  let b : Fin n := ⟨0,(x a).val.zero_le.trans_lt (x a).isLt⟩
  have spot : ∃ u, (∀ y, f y ≠ 0 → y = u ∨ y ∈ pivots G e) ∧ z ∉ omitted positionIndex I H u := by
    by_cases h : ∃ u, f u ≠ 0 ∧ u ∉ pivots G e
    · obtain ⟨u,hu⟩ := h
      refine ⟨u,fun y hy => or_iff_not_imp_right.mpr (fun miss => single ⟨hy,miss⟩ hu),?_⟩
      exact fun eq => hu.2 (clean u hu.1 fun i hi =>
        (congrFun (show z.val = fun j => u j.val from eq) ⟨i,hi⟩).symm)
    push Not at h
    refine ⟨fun _ => b,fun y hy => Or.inr (h y hy),fun eq => ?_⟩
    have same : x a = b := congrFun (show z.val = fun _ => b from eq) ⟨a,ha⟩
    have lt := high a ha
    rw [same] at lt
    exact (Nat.not_lt_of_ge pos) lt
  obtain ⟨u,hu,ok⟩ := spot
  obtain ⟨tests,bad⟩ := system_tests p b size ⟨a,ha⟩ kill down hu
  have good : z ∉ tests.bad := by rwa [bad]
  let T := Matrix.of fun u (_ : Unit) => upperMatrix positionIndex f I H u z
  have hit : 0 < T.rank := by
    by_contra! h
    have zero : T.rank = 0 := Nat.eq_zero_of_le_zero h
    rw [Matrix.rank_eq_finrank_span_cols] at zero
    have mem : T.col () ∈ Submodule.span K (Set.range T.col) := Submodule.subset_span ⟨_,rfl⟩
    rw [Submodule.finrank_eq_zero.mp zero,Submodule.mem_bot] at mem
    have eq : f (stitch I (fun i => x i) (fun i => x i)) = 0 := congrFun mem (fun i => x i)
    have recover : stitch I (fun i => x i) (fun i => x i) = x := by
      funext a
      by_cases h : a ∈ I <;> simp [stitch,h]
    exact ne (recover ▸ eq)
  refine (Nat.le_mul_of_pos_right (H+1) hit).trans ?_
  refine cube_charge (Nat.succ_pos H) T tests.A tests.C ∅ (loss:=0) (by simp) ?_ ?_
    tests.cross tests.count ?_
  · intro u
    obtain ⟨d,h,eq⟩ := tests.interp u
    exact ⟨d,h,fun y w hw => eq y w ⟨z,good,hw.choose_spec.2⟩⟩
  · intro l d
    have h := tests.annihilate l (fun w => if w = z then d () else 0)
    rw [sum_eq_single z] at h
    · simpa [T] using h
    · intro w _ hw; simp [hw]
    · simp
  · intro g
    obtain ⟨S,hs⟩ := tests.axes g
    exact (one_column (f:=f) hs x).trans (price S hs.1)

/-- A cut and its relative complement have the same rank when unused
axes of the ambient table are constant. -/
theorem relative_cut (onI : On I f) (S : Finset (Fin m)) :
    (fullCut f (I \ S)).rank = (fullCut f S).rank := by
  have eq : fullCut f (I \ S) = (fullCut f S).transpose := by
    ext x y
    apply onI
    intro a ha
    simp [ha,ite_not]
  rw [eq,Matrix.rank_transpose]

theorem small_axis (a : Fin m) (low : ∀ x, f x ≠ 0 → (x a).val < r) :
    (fullCut f {a}).rank ≤ r := by
  let D := univ.filter fun i : Fin n => i.val < r
  have card : D.card ≤ (range r).card := card_le_card_of_injOn Fin.val
    (fun _ h => mem_range.mpr (mem_filter.mp h).2) (fun _ _ _ _ => Fin.ext)
  have h := fullCut_insert (f:=f) (notMem_empty a) D
    (fun x hx => mem_filter.mpr ⟨mem_univ _,low x hx⟩)
  refine h.trans ((Nat.mul_le_mul_right _ (fullCut_empty f)).trans ?_)
  simpa using card

/-- An injective code for the nonzero rows on the indicated axes. -/
private theorem coded_rank {A : Type} (D : Finset A) (code : Positions m n → A)
    (onI : On I f) (S : Finset (Fin m)) (read : ∀ x y, code x = code y → ∀ a ∈ S, x a = y a)
    (localCode : ∀ x y, (∀ a ∈ S, x a = y a) → code x = code y)
    (hit : ∀ x, f x ≠ 0 → code x ∈ D) : (fullCut f S).rank ≤ D.card := by
  let A' := fullCut f S
  let rows := fun c : ↥D => if h : ∃ x, code x = c.val then A'.row h.choose else 0
  rw [Matrix.rank_eq_finrank_span_row,← Fintype.card_coe]
  refine (Submodule.finrank_mono ?_).trans (finrank_range_le_card rows)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  by_cases hx : code x ∈ D
  · have h : ∃ y, code y = (⟨code x,hx⟩ : ↥D).val := ⟨x,rfl⟩
    refine Submodule.subset_span ⟨⟨_,hx⟩,?_⟩
    rw [show rows ⟨_,hx⟩ = A'.row h.choose from dite_eq_left h]
    funext y
    apply onI
    intro a _
    by_cases ha : a ∈ S
    · simp only [ite_eq_left ha,read _ x h.choose_spec a ha]
    · simp only [ite_eq_right ha]
  · have zero : A'.row x = 0 := by
      funext y
      by_contra ne
      exact hx ((localCode _ x (fun _ ha => ite_eq_left ha)) ▸ hit _ ne)
    rw [zero]
    exact Submodule.zero_mem _

/-- The low rows and the surviving column codes on the other axes each
cost at most `r`. -/
theorem strip_rank {A : Type} (D : Finset A) (card : D.card ≤ r)
    (onI : On I f) (a : Fin m) (ha : a ∈ I) (code : Positions m n → A)
    (same : ∀ x y, code x = code y ↔ ∀ b ∈ I \ {a}, x b = y b)
    (high : ∀ x, f x ≠ 0 → r ≤ (x a).val → code x ∈ D) :
    (fullCut f {a}).rank ≤ 2*r := by
  let g : Table (Fin m) (Fin n) K := fun x => if (x a).val < r then f x else 0
  let k := f - g
  have onK : On I k := by
    intro x y h
    simp only [k,Pi.sub_apply,g,h a ha,onI x y h]
  have low : (fullCut g {a}).rank ≤ r := by
    apply small_axis
    exact fun x h => by by_contra e; exact h (ite_eq_right e)
  have upper : (fullCut k {a}).rank ≤ r := by
    rw [← relative_cut onK]
    refine (coded_rank D code onK _ (fun x y => (same x y).mp) (fun x y => (same x y).mpr) ?_).trans card
    intro x hx
    simp only [k,Pi.sub_apply,g] at hx
    split at hx
    · exact (hx (sub_self _)).elim
    · exact high x (by simpa using hx) (by omega)
  let B := fullCut g {a}
  let C := fullCut k {a}
  have eq : (fullCut f {a}).mulVecLin = B.mulVecLin + C.mulVecLin := by
    have add : fullCut f {a} = B + C := by
      ext x y
      simp [B,C,k,fullCut]
    rw [add]
    exact LinearMap.ext (Matrix.add_mulVec B C)
  rw [two_mul,Matrix.rank,eq]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add low upper))

#check fibre_price
#print axioms fibre_price
#check strip_rank
#print axioms strip_rank
end SliceCore.Block.Joint.GridTest
