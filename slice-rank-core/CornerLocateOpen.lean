module

public import CornerProductsOpen
public import GenericGrid

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module MvPolynomial

variable {K D R P : Type} [Field K] [Fintype D] [Fintype R]

/-- Keep one minor of the indicated specialization, not necessarily a maximum. -/
private theorem keep_rank (M : Matrix R D (MvPolynomial P K)) (u : P → K) :
    ∃ q : MvPolynomial P K, eval u q ≠ 0 ∧ ∀ v, eval v q ≠ 0 →
      (M.map (eval u)).rank ≤ (M.map (eval v)).rank := by
  let A := M.map (eval u)
  obtain ⟨J,c,hc,sc,lc⟩ := exists_linearIndependent' K A.col
  let _ := Fintype.ofInjective c hc
  let B := A.submatrix id c
  have cols : A.rank = B.rank := by
    rw [A.rank_eq_finrank_span_cols,B.rank_eq_finrank_span_cols,← sc]
    rfl
  have width : B.rank = Fintype.card J := by
    rw [B.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card lc
  obtain ⟨L,r,hr,sr,lr⟩ := exists_linearIndependent' K B.row
  let _ := Fintype.ofInjective r hr
  have height : B.rank = Fintype.card L := by
    rw [B.rank_eq_finrank_span_row,← sr,finrank_span_eq_card lr]
  let e := Fintype.equivOfCardEq (width.symm.trans height)
  refine ⟨(M.submatrix (r ∘ e) c).det,?_,fun v hv => ?_⟩
  · rw [RingHom.map_det_submatrix,← Matrix.nonsingular_iff_det_ne_zero]
    exact Matrix.Nonsingular.of_linearIndependent_row (lr.comp e e.injective)
  rw [RingHom.map_det_submatrix] at hv
  exact (cols.trans width).le.trans ((Matrix.rank_of_det_ne_zero hv).symm.le.trans
    (Matrix.rank_submatrix_le _ _ _))

omit [Fintype R] in
private theorem jump (M : Matrix (Option R) D K) :
    (M.submatrix some id).rank < M.rank ↔
      ∃ w, M.mulVecLin w none ≠ 0 ∧ ∀ r, M.mulVecLin w (some r) = 0 := by
  let A := (M.submatrix some id).mulVecLin
  let B := M.mulVecLin
  have off (w) : w ∈ A.ker ↔ ∀ r, B w (some r) = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h r => congrFun h r,fun h => funext h⟩
  have sub : B.ker ≤ A.ker := fun w h => (off w).mpr fun r =>
    congrFun (LinearMap.mem_ker.mp h) (some r)
  have l := A.finrank_range_add_finrank_ker
  have r := B.finrank_range_add_finrank_ker
  change finrank K A.range < finrank K B.range ↔ _
  constructor
  · intro lt
    by_contra! bad
    have rev : A.ker ≤ B.ker := by
      intro w hw
      rw [LinearMap.mem_ker]
      funext i
      cases i with
      | some j => exact (off w).mp hw j
      | none =>
        by_contra ne
        obtain ⟨j,hj⟩ := bad w ne
        exact hj ((off w).mp hw j)
    have := Submodule.finrank_mono rev
    omega
  · rintro ⟨w,ne,h⟩
    have lt : B.ker < A.ker := lt_of_le_not_ge sub fun rev =>
      ne (congrFun (LinearMap.mem_ker.mp (rev ((off w).mpr h))) none)
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega

variable {I L : Type} [Fintype I] [Fintype L] {z : I → ℕ}

abbrev Rect (z : I → ℕ) := (i : I) → Fin (z i)
abbrev Var (z : I → ℕ) := Σ i, Fin (z i)
abbrev Changes (z : I → ℕ) (K : Type) := (i : I) → Matrix (Fin (z i)) (Fin (z i)) K

def act {A : Type} [CommRing A] (B : Changes z A) : Matrix (Rect z) (Rect z) A :=
  Matrix.of fun r s => ∏ i, B i (r i) (s i)

private theorem act_mul (A B : Changes z K) (r s : Rect z) :
    (act A * act B) r s = ∏ i, (A i * B i) (r i) (s i) := by
  simp only [Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]
  rfl

private def shear (c : Rect z) (i : I) : Matrix (Fin (z i)) (Fin (z i)) (MvPolynomial (Var z) K) :=
  Matrix.of fun r s => if r = c i then (if s = c i then 1 else 0) else
    (if s = r then X ⟨i,c i⟩ else 0) - (if s = c i then X ⟨i,r⟩ else 0)

private def undo (c : Rect z) (v : Var z → K) (i : I) : Matrix (Fin (z i)) (Fin (z i)) K :=
  Matrix.of fun r s => if s = c i then v ⟨i,r⟩ else if s = r then 1 else 0

omit [Fintype I] in
private theorem axis_undo (c : Rect z) (v : Var z → K) (i : I) (r s : Fin (z i)) :
    (undo c v i * (shear c i).map (eval v)) r s = if r = s then v ⟨i,c i⟩ else 0 := by
  rw [Matrix.mul_apply]
  rw [← sum_subset (subset_univ ({r,c i} : Finset (Fin (z i))))]
  · by_cases hr : r = c i
    · subst r; simp [undo,shear,eq_comm]
    rw [sum_insert (by simpa using hr),sum_singleton]
    by_cases hs : s = c i
    · subst s; simp [undo,shear,hr,Ne.symm hr]
    by_cases e : r = s
    · subst s; simp [undo,shear,hr]
    simp [undo,shear,hr,hs,e,Ne.symm e]
  · intro a _ ha
    simp only [mem_insert,mem_singleton,not_or] at ha
    simp [undo,ha.1,ha.2]

/-- Undo the simultaneous row changes. No rational inverse is needed: their
left inverse up to a common factor has the desired columns at the corner. -/
private theorem recover (c : Rect z) (v : Var z → K) (t : Rect z → K)
    (h : ∀ r, r ≠ c → (act (fun i => (shear c i).map (eval v))).mulVec t r = 0)
    (r : Rect z) :
    (∏ i, v ⟨i,c i⟩) * t r = (∏ i, v ⟨i,r i⟩) * t c := by
  let B : Changes z K := fun i => (shear c i).map (eval v)
  have diag (s : Rect z) : (act (undo c v) * act B) r s =
      if r = s then ∏ i, v ⟨i,c i⟩ else 0 := by
    rw [act_mul]
    simp only [B,axis_undo]
    by_cases he : r = s
    · subst s; simp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have top : (act B).mulVec t c = t c := by
    change (∑ s, act B c s * t s) = _
    rw [sum_eq_single c]
    · simp [act,B,shear]
    · intro s _ hs
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
      exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by simp [B,shear,hi])) _
    · simp
  calc
    _ = (act (undo c v) * act B).mulVec t r := by
      change _ = ∑ s, (act (undo c v) * act B) r s * t s
      simp [diag,ite_mul]
    _ = _ := by
      rw [← Matrix.mulVec_mulVec]
      change (∑ s, act (undo c v) r s * (act B).mulVec t s) = _
      rw [sum_eq_single c]
      · rw [top]; simp [act,undo]
      · exact fun s _ hs => mul_eq_zero_of_right _ (h s hs)
      · simp

/-- The rows of the actual restricted tensor columns except for the high
corner, after independent changes of the high axes. -/
def offRows (c : Rect z) (T : D → Rect z → L → K) (B : Changes z K) :
    Matrix ({r : Rect z // r ≠ c} × L) D K :=
  Matrix.of fun p d => (act B).mulVec (fun s => T d s p.2) p.1.val

def entries (c : Rect z) (T : D → Rect z → L → K) : Matrix ({r : Rect z // r ≠ c} × L) D K :=
  Matrix.of fun p d => T d p.1.val p.2

/-- Genericity only at the off-corner set of physical entries. -/
def MaxOff (c : Rect z) (T : D → Rect z → L → K) : Prop :=
  ∀ B : Changes z K, (offRows c T B).rank ≤ (entries c T).rank

/-- From one isolated corner at a maximal off-corner rank, obtain an open
family of decomposable slices in the *same* tensor space. -/
theorem open_lifts (c : Rect z) (T : D → Rect z → L → K) (f : L → K)
    (best : MaxOff c T) (a : D → K) (nz : (∑ x, f x * ∑ d, T d c x * a d) ≠ 0)
    (zero : ∀ r, r ≠ c → ∀ x, (∑ d, T d r x * a d) = 0) :
    ∃ q : MvPolynomial (Var z) K, q ≠ 0 ∧ ∀ v, eval v q ≠ 0 →
      ∃ (w : L → K) (b : D → K), (∑ x, f x * w x) ≠ 0 ∧
        ∀ r x, (∏ i, v ⟨i,r i⟩) * w x = ∑ d, T d r x * b d := by
  let M : Matrix (Option ({r : Rect z // r ≠ c} × L)) D (MvPolynomial (Var z) K) :=
    Matrix.of fun p d => p.elim (C (∑ x, f x * T d c x))
      (fun h => ∑ s, act (shear c) h.1.val s * C (T d s h.2))
  let u : Var z → K := fun p => if p.2 = c p.1 then 1 else 0
  let A (v : Var z → K) := M.map (eval v)
  have off (v) : (A v).submatrix some id = offRows c T (fun i => (shear c i).map (eval v)) := by
    ext p d
    simp [A,M,offRows,act,Matrix.mulVec,dotProduct]
  have base : (A u).submatrix some id = entries c T := by
    rw [off]
    ext p d
    let B : Changes z K := fun i => (shear c i).map (eval u)
    have e (i) (r s : Fin (z i)) : B i r s = if s = r then 1 else 0 := by
      by_cases h : r = c i
      · simp [B,shear,h]
      by_cases hr : s = r <;> by_cases hs : s = c i <;> simp [B,shear,u,h,hr,hs]
      grind
    change (∑ s, act B p.1.val s * T d s p.2) = T d p.1.val p.2
    rw [sum_eq_single p.1.val]
    · simp [act,e]
    · intro s _ hs
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
      exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by rw [e,ite_eq_right hi])) _
    · simp
  have hit (v b) : (A v).mulVecLin b none = ∑ x, f x * ∑ d, T d c x * b d := by
    change (∑ d, A v none d * b d) = _
    simp only [A,M,Matrix.map_apply,Matrix.of_apply,Option.elim_none,eval_C,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have j : (entries c T).rank < (A u).rank := by
    rw [← base,jump]
    refine ⟨a,by rwa [hit],fun p => ?_⟩
    change ((A u).submatrix some id).mulVecLin a p = 0
    rw [base]
    exact zero _ p.1.property _
  obtain ⟨p,hp,keep⟩ := keep_rank M u
  let q := p * ∏ i, (X ⟨i,c i⟩ : MvPolynomial (Var z) K)
  have good : eval u q ≠ 0 := by simpa [q,u] using hp
  refine ⟨q,fun h => good (by rw [h,map_zero]),fun v hv => ?_⟩
  simp only [q,map_mul,map_prod,eval_X] at hv
  have lt : ((A v).submatrix some id).rank < (A v).rank := by
    rw [off]
    exact (best _).trans_lt (j.trans_le (keep v (left_ne_zero_of_mul hv)))
  obtain ⟨b,hb,h⟩ := (jump _).mp lt
  rw [hit] at hb
  let k := ∏ i, v ⟨i,c i⟩
  have hk : k ≠ 0 := right_ne_zero_of_mul hv
  refine ⟨fun x => (∑ d, T d c x * b d) / k,b,?_,fun r x => ?_⟩
  · simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
    exact mul_ne_zero hb (inv_ne_zero hk)
  rw [← mul_div_assoc,div_eq_iff hk,mul_comm _ k]
  symm
  apply recover c v (fun y => ∑ d, T d y x * b d) _ r
  intro s hs
  let p' : {r : Rect z // r ≠ c} × L := (⟨s,hs⟩,x)
  have hz : ((A v).submatrix some id).mulVecLin b p' = 0 := h p'
  rw [off] at hz
  simp only [offRows,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    p',mul_sum,sum_mul,mul_assoc] at hz ⊢
  rw [sum_comm] at hz
  exact hz

#check open_lifts
#print axioms open_lifts
end SliceCore.Corner.Locate
