module

public import CornerLocateSystem
public import CrossDensity

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module MvPolynomial Block Block.Joint Submodule

variable {K : Type} [Field K] {n t b : ℕ} {I : Finset (Fin 4)}
  {G : System (univ : Finset (Fin 4)) (Fin n) K t} {f : Table (Fin 4) (Fin n) K}

namespace Two

private theorem axes (card : I.card = 2) :
    ∃ i j : ↥I, i ≠ j ∧ ∀ a : ↥I, a = i ∨ a = j := by
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp card
  refine ⟨⟨i,by simp [eq]⟩,⟨j,by simp [eq]⟩,fun e => ne (congrArg Subtype.val e),fun a => ?_⟩
  have ha : a.val ∈ ({i,j} : Finset (Fin 4)) := eq ▸ a.property
  rw [mem_insert,mem_singleton] at ha
  exact ha.imp Subtype.ext Subtype.ext

variable (i j : ↥I) (z : Col I (Fin n))

private def pair (x y : Fin n) : Row I (Fin n) := fun a => if a = i then x else y

private theorem recover (all : ∀ a : ↥I, a = i ∨ a = j) (r : Row I (Fin n)) :
    pair i (r i) (r j) = r := by
  funext a
  by_cases h : a = i
  · exact (ite_eq_left h).trans (congrArg r h.symm)
  · exact (ite_eq_right h).trans (congrArg r ((all a).resolve_left h).symm)

/-- Reshape the restricted table, filling entries outside the low square with zero. -/
private def square (b : ℕ) : (↥(initialBox I z b).low → K) →ₗ[K] (Fin n → Fin n → K) where
  toFun v x y := if h : pair i x y ∈ (initialBox I z b).low then v ⟨_,h⟩ else 0
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

private theorem factor (all : ∀ a : ↥I, a = i ∨ a = j)
    (small : ∀ x, f (combine I x z) ≠ 0 → ∀ a : ↥I, (x a).val + 1 < b) :
    ∃ l, (initialBox I z b).Factors f (square i z b) l := by
  obtain ⟨l,hl⟩ := initial_factor f z small
  let back : (Fin n → Fin n → K) →ₗ[K] (↥(initialBox I z b).low → K) :=
    { toFun := fun M x => M (x.val i) (x.val j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨l.comp back,fun v => ?_⟩
  rw [← hl,LinearMap.comp_apply]
  apply congrArg l
  funext x
  simp [back,Box.project,square,recover i j all,x.property]

private theorem coeff [DecidableEq (Row I (Fin n))] (ne : i ≠ j)
    (all : ∀ a : ↥I, a = i ∨ a = j) (r : Row I (Fin n))
    (x y : Fin n) :
    (initialBox I z b).project (square i z b) (Pi.single r (1 : K)) x y =
      if x = r i then if y = r j then
        if x.val + 1 < b then if y.val + 1 < b then 1 else 0 else 0 else 0 else 0 := by
  have eq : pair i x y = r ↔ x = r i ∧ y = r j := by
    constructor
    · intro h
      exact ⟨by simpa [pair] using congrFun h i,by simpa [pair,ne.symm] using congrFun h j⟩
    · rintro ⟨hx,hy⟩
      rw [hx,hy]
      exact recover i j all r
  have mem : pair i x y ∈ (initialBox I z b).low ↔ x.val + 1 < b ∧ y.val + 1 < b := by
    simp only [initialBox,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      exact ⟨by simpa [pair] using h i,by simpa [pair,ne.symm] using h j⟩
    · rintro ⟨hx,hy⟩ a
      unfold pair
      split <;> assumption
  simp only [Box.project,square,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,eq,
    dite_eq_ite,mem,← ite_and]
  simp only [and_assoc,and_comm]

private theorem term [DecidableEq (Row I (Fin n))] (ne : i ≠ j)
    (all : ∀ a : ↥I, a = i ∨ a = j) (b : ℕ)
    (u v : Fin n → K) (r : Row I (Fin n)) :
    (∑ x, ∑ y, u x * v y *
      (initialBox I z b).project (square i z b) (Pi.single r (1 : K)) x y) =
    (if (r i).val + 1 < b then u (r i) else 0) *
    (if (r j).val + 1 < b then v (r j) else 0) := by
  rw [sum_eq_single (r i)]
  · rw [sum_eq_single (r j)]
    · rw [coeff i j z ne all]
      simp only [ite_true]
      split_ifs <;> simp
    · intro w _ hw; simp [coeff i j z ne all,hw]
    · simp
  · intro w _ hw; simp [coeff i j z ne all,hw]
  · simp

private theorem cut (ne : i ≠ j) (all : ∀ a : ↥I, a = i ∨ a = j) (b k : ℕ)
    (A : Finset (Fin 4)) (p : Cross.Param (Fin n) (Fin n) k → K) :
    ((initialBox I z b).testCut (square i z b) (Cross.test K _ _ k) A p).rank ≤ k := by
  let u (l : Fin k) (x : Fin n) := if x.val + 1 < b then p (.inl (l,x)) else 0
  let v (l : Fin k) (y : Fin n) := if y.val + 1 < b then p (.inr (l,y)) else 0
  let L : Matrix (Box.Fixed I A (Fin n)) (Fin k) K := Matrix.of fun x l =>
    (if h : i.val ∉ A then u l (x ⟨i,h⟩) else 1) * (if h : j.val ∉ A then v l (x ⟨j,h⟩) else 1)
  let R : Matrix (Fin k) (Box.Free I A (Fin n)) K := Matrix.of fun l y =>
    (if h : i.val ∈ A then u l (y ⟨i,h⟩) else 1) * (if h : j.val ∈ A then v l (y ⟨j,h⟩) else 1)
  have eq : (initialBox I z b).testCut (square i z b) (Cross.test K _ _ k) A p = L * R := by
    ext x y
    rw [Box.testCut,Matrix.of_apply,Cross.eval_test,Matrix.mul_apply]
    refine sum_congr rfl fun l _ => ?_
    let r := Box.join I A (x,y)
    trans u l (r i) * v l (r j)
    · -- Match the equality instance in `Box.testCut`, defined for arbitrary alphabets.
      let : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
      exact term i j z ne all b (fun x => p (.inl (l,x))) (fun y => p (.inr (l,y))) r
    · by_cases hi : i.val ∈ A <;> by_cases hj : j.val ∈ A <;>
        simp [r,Box.join,L,R,hi,hj]
      exact mul_comm _ _
  rw [eq]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans_eq (Fintype.card_fin k))

private theorem dim (fixed : ∀ j, (G.D j).card + 2 ≤ 4) (card : I.card = 2)
    (a : Fin n) (b : ℕ) :
    finrank K ((initialBox I z b).localSpace G a (square i z b)) ≤
      Fintype.card {j // Local I (G.D j)} := by
  let B := initialBox I z b
  let c : Row I (Fin n) := fun _ => a
  let U (j : {j // Local I (G.D j)}) := B.project (square i z b) ((locals G I a).col (j.val,c))
  refine le_trans (Submodule.finrank_mono (t := span K (Set.range U)) ?_) (finrank_range_le_card U)
  apply span_le.mpr
  rintro _ ⟨⟨j,r⟩,rfl⟩
  change B.project (square i z b) ((locals G I a).col (j,r)) ∈ span K (Set.range U)
  by_cases h : Local I (G.D j)
  · have eq : Iᶜ = G.D j := by
      apply eq_of_subset_of_card_le (fun x hx => h x (mem_compl.mp hx))
      rw [card_compl,Fintype.card_fin,card]
      have := fixed j
      omega
    by_cases hr : r = c
    · subst r; exact subset_span ⟨⟨j,h⟩,rfl⟩
    have keyeq (x : Row I (Fin n)) : key I (G.D j) a x = c := by
      funext l; simp [key,← eq,l.property,c]
    have zero : (locals G I a).col (j,r) = 0 := by
      funext x; simp [locals,Matrix.col,column,keyeq,Ne.symm hr]
    rw [zero,map_zero]; exact zero_mem _
  · have zero : (locals G I a).col (j,r) = 0 := by
      funext x; simp [locals,Matrix.col,column,h]
    rw [zero,map_zero]; exact zero_mem _

end Two

/-- Two low axes: each local generator contributes at most one matrix, and
all remote cuts have rank at most the square-root cost. -/
theorem Certified.two [Infinite K] (cert : Certified G f) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (outside : ∃ a, a ∉ I) (z : Col I (Fin n)) (size : ∀ i, b ≤ (z i).val + 1)
    (nz : ∃ x, f (combine I x z) ≠ 0)
    (small : ∀ x, f (combine I x z) ≠ 0 → ∀ a : ↥I, (x a).val + 1 < b)
    (card : I.card = 2) :
    b ≤ Fintype.card (Remote G I) * Nat.sqrt (Fintype.card {j // Local I (G.D j)} + 1) := by
  obtain ⟨i,j,ne,all⟩ := Two.axes card
  obtain ⟨l,fac⟩ := Two.factor i j z all small
  let a := z ⟨outside.choose,outside.choose_spec⟩
  let U := (initialBox I z b).localSpace G a (Two.square i z b)
  let T := Module.finBasis K U
  let S := U.subtype ∘ T
  have sp : span K (Set.range S) = U := by
    rw [show S = U.subtype ∘ T from rfl,Set.range_comp,← map_span,T.span_eq,
      Submodule.map_top,range_subtype]
  let d := Fintype.card {j // Local I (G.D j)}
  let k := Nat.sqrt (d+1)
  let order : Fin (Fintype.card (Remote G I)) ⊕ Fin 0 ≃ Remote G I :=
    Fintype.equivOfCardEq (by simp)
  refine cert.height outside z size nz small _ l fac a order (fun i => Fin.elim0 i)
    (Cross.test K _ _ k) S sp (fun w hw => ?_) (fun _ p => Two.cut i j z ne all b k _ p)
  apply Cross.dense_extra_dim (T.linearIndependent.map' U.subtype U.ker_subtype)
    (show w ∉ span K (Set.range S) from sp.symm ▸ hw)
  let s (x : Option (Fin (finrank K U))) := x.elim w S
  have sub : insert w (Set.range S) ⊆ Set.range s := by
    rintro _ (rfl|⟨x,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some x,rfl⟩
  refine lt_of_le_of_lt ((Submodule.finrank_mono (span_mono sub)).trans
    (finrank_range_le_card s)) ?_
  rw [Fintype.card_option,Fintype.card_fin,sq]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Two.dim i z fixed card a b) 1) (Nat.lt_succ_sqrt (d+1))

#check Certified.two
#print axioms Certified.two
end SliceCore.Corner.Locate
