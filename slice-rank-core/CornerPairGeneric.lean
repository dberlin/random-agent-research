module

public import CornerPair

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module MvPolynomial Block Block.Joint

variable {K D J : Type} [Field K] {m n t : ℕ}

/-- At a changed axis, the letter of the earlier row can only decrease
under the swap. The largest changed pair of the target can only increase. -/
private theorem sorted_swap_lt {u v w : Positions m n} (le : ∀ a, u a ≤ v a)
    (early : sorted m n w < sorted m n u) :
    sorted m n (fun a => Equiv.swap (u a) (v a) (w a)) < sorted m n v := by
  let σ a := Equiv.swap (u a) (v a)
  change word w < word u at early
  obtain ⟨p,before,diff⟩ := early
  obtain ⟨⟨r,i⟩,rfl⟩ := (toLex.trans OrderDual.toDual).surjective p
  change (if w i = r then (1 : Fin 2) else 0) < if u i = r then 1 else 0 at diff
  have ur : u i = r := by
    by_contra h
    rw [ite_eq_right h] at diff
    omega
  subst r
  have wi : w i ≠ u i := by
    intro h
    rw [h] at diff
    exact lt_irrefl _ diff
  let P (x : Positions m n) (a : Fin m) := toLex (x a,a)
  have rise (a) : P u a ≤ P v a := by
    rcases (le a).eq_or_lt with h | h
    · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨h,le_rfl⟩)
    exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
  have lower (a) (ne : w a ≠ u a) : toLex (σ a (w a),a) < P u i := by
    have bound : P w a < P u i := by
      rcases lt_trichotomy (P w a) (P u i) with h | h | h
      · exact h
      · have e : (w a,a) = (u i,i) := toLex.injective h
        obtain rfl : a = i := congrArg Prod.snd e
        exact (ne (congrArg Prod.fst e)).elim
      · have e := before (OrderDual.toDual (P w a)) h
        change (if w a = w a then (1 : Fin 2) else 0) = if u a = w a then 1 else 0 at e
        simp [ne.symm] at e
    by_cases h : w a = v a
    · rw [h, show σ a (v a) = u a from Equiv.swap_apply_right _ _]
      apply lt_of_le_of_lt _ bound
      simpa only [P,h] using rise a
    rw [show σ a (w a) = w a from Equiv.swap_apply_of_ne_of_ne ne h]
    exact bound
  let s := univ.filter fun a => w a ≠ u a
  obtain ⟨k,hk,last⟩ := exists_max_image s (P v) ⟨i,mem_filter.mpr ⟨mem_univ _,wi⟩⟩
  have top := (rise i).trans (last i (mem_filter.mpr ⟨mem_univ _,wi⟩))
  change word (fun a => σ a (w a)) < word v
  refine ⟨OrderDual.toDual (P v k),?_,?_⟩
  · intro j hj
    obtain ⟨⟨b,a⟩,rfl⟩ := (toLex.trans OrderDual.toDual).surjective j
    change P v k < toLex (b,a) at hj
    change (if σ a (w a) = b then (1 : Fin 2) else 0) = if v a = b then 1 else 0
    by_cases h : w a = u a
    · rw [h,show σ a (u a) = v a from Equiv.swap_apply_left _ _]
    have lo := ((lower a h).trans_le top).trans hj
    have hi := (last a (mem_filter.mpr ⟨mem_univ _,h⟩)).trans_lt hj
    rw [ite_eq_right (show σ a (w a) ≠ b by intro e; rw [e] at lo; exact lt_irrefl _ lo),
      ite_eq_right (show v a ≠ b by intro e; unfold P at hi; rw [e] at hi; exact lt_irrefl _ hi)]
  · have ne : σ k (w k) ≠ v k := by
      have h := (lower k (mem_filter.mp hk).2).trans_le top
      intro e
      rw [e] at h
      exact lt_irrefl _ h
    change (if σ k (w k) = v k then (1 : Fin 2) else 0) < if v k = v k then 1 else 0
    rw [ite_eq_right ne,ite_eq_left rfl]
    decide

variable [Fintype D] {G : System (univ : Finset (Fin m)) (Fin n) K t}

private theorem ordered_pivot [Fintype J] [LinearOrder J] (e : Positions m n ≃ J)
    {T : D → Table (Fin m) (Fin n) K} (pres : Box.Presents T G.space)
    (M : Matrix J D K) (entries : ∀ j d, M j d = T d (e.symm j)) (i : J) :
    i ∈ probePivots (reading e) G.space ↔
      i ∈ probePivots (fun j => LinearMap.proj j) M.mulVecLin.range := by
  have evalM (c : D → K) (j) : M.mulVecLin c j = ∑ d, T d (e.symm j) * c d :=
    sum_congr rfl fun d _ => congrArg (· * c d) (entries j d)
  rw [mem_probePivots, mem_probePivots]
  constructor
  · rintro ⟨g,hit,zero⟩
    obtain ⟨c,hc⟩ := (pres g.val).mp g.property
    have eq (j) : M.mulVecLin c j = reading e j g.val := (evalM c j).trans (hc _).symm
    exact ⟨⟨_,c,rfl⟩,fun h => hit ((eq i).symm.trans h),fun j hj => (eq j).trans (zero j hj)⟩
  · rintro ⟨⟨_,c,rfl⟩,hit,zero⟩
    exact ⟨⟨_,(pres _).mpr ⟨c,fun _ => rfl⟩⟩,fun h => hit ((evalM c i).trans h),
      fun j hj => (evalM c j).symm.trans (zero j hj)⟩

/-- All physical row tests at a common maximum suffice for descent in the
sorted order, including its tie-break by axis. -/
theorem sorted_down {T : D → Table (Fin m) (Fin n) K} {x : Parameters m n → K}
    (pres : Box.Presents (fun d => axisChange x (T d)) G.space)
    (best : MaximalTests (physical T) x) : Down positionIndex (pivots G (sorted m n)) := by
  let e := sorted m n
  let M := (physical T).submatrix e.symm id
  have maxM : MaximalTests M x := by
    intro s r y
    exact best_rows best (fun i : ↥s => e.symm (r i.val)) y
  have lead := ordered_pivot e pres (M.map (eval x)) (fun j d => physical_eval T x _ d)
  intro v pivot u h
  have le (a) : u a ≤ v a := Nat.le_of_succ_le_succ (h a)
  let σ a := Equiv.swap (u a) (v a)
  let τ := fun j => e (fun a => σ a (e.symm j a))
  let y : Parameters m n → K := fun p => x (p.1,σ p.1 p.2.1,p.2.2)
  have inv : Function.Involutive τ := by
    intro j
    simp [τ,σ]
  have target : τ (e u) = e v := by simp [τ,σ]
  have relabel : M.map (eval y) = (M.map (eval x)).submatrix τ id := by
    ext j d
    change (physical T).map (eval y) (e.symm j) d = (physical T).map (eval x) (e.symm (τ j)) d
    rw [physical_eval, physical_eval]
    simp only [τ,Equiv.symm_apply_apply]
    rfl
  apply (lead _).mpr
  apply maxM.lower τ inv y relabel
  · rw [target]
    intro j hj
    apply sorted_swap_lt le
    simpa only [e,Equiv.apply_symm_apply] using hj
  · rw [target]
    exact (lead _).mp pivot

/-- Normal separators with downward-closed augmented pivots in the same
physical coordinates as the off-corner rank maxima. -/
theorem generic_separators_down {A : Type} [Finite A] (F : Subfield K) [Infinite F]
    {r : A → ℕ} (G : ∀ a, System (univ : Finset (Fin m)) (Fin n) K (r a))
    (u : A → Table (Fin m) (Fin n) K) (fail : ∀ a, u a ∉ (G a).space) :
    ∃ (x : Parameters m n → K) (P : Sketch (univ : Finset (Fin m)) (Fin n) K),
      (∀ p, x p ∈ F) ∧ P.act univ = axisChange x ∧ Function.Injective (P.act univ) ∧
      ∀ a, ∃ f : Table (Fin m) (Fin n) K,
        Certified ((P.image (G a)).pencil (P.act univ (u a)) (on_univ _)) f ∧
        Down positionIndex (pivots ((P.image (G a)).pencil (P.act univ (u a)) (on_univ _))
          (sorted m n)) ∧
        (∀ v ∈ (P.image (G a)).space, (∑ z, f z * v z) = 0) ∧
        (∑ z, f z * P.act univ (u a) z) = 1 := by
  let U a := ((G a).pencil (u a) (on_univ _)).space
  let T a := Module.finBasis K (U a)
  obtain ⟨x,base,inj,best⟩ := generic_boxes F (D := fun a => Fin (finrank K (U a)))
    (fun a i => (T a i).val)
  obtain ⟨P,act⟩ := basis_sketch x
  rw [← act] at inj
  refine ⟨x,P,base,act,inj,fun a => ?_⟩
  let H := P.image (G a)
  let v := P.act univ (u a)
  let A' := H.pencil v (on_univ _)
  have out : v ∉ H.space := by
    rw [show H.space = (G a).space.map (P.act univ) from (space_image inj (G a)).symm]
    rintro ⟨w,hw,e⟩
    exact fail a (inj e ▸ hw)
  have pencil : A'.space = H.space ⊔ Submodule.span K {v} := pencil_space H v
  have sub : H.space ≤ A'.space := pencil.symm ▸ le_sup_left
  have mem : v ∈ A'.space := by
    rw [pencil]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨f,kill,supp,zero,one⟩ := separator A' (sorted m n) sub (pencil_proper H v) v mem out
  have im : (U a).map (axisChange x) = A'.space := by
    rw [← act]
    exact augmented_image inj (G a) (u a)
  have pres := map_columns (T a) (axisChange x)
  rw [im] at pres
  exact ⟨f,⟨kill,supp,_,_,pres,(best a).2⟩,sorted_down pres (best a).1,zero,one⟩

#check sorted_down
#print axioms sorted_down
#check generic_separators_down
#print axioms generic_separators_down
end SliceCore.Corner.Locate
