module

public import PureWords
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section
namespace PureWords
open Classical Matrix MvPolynomial

/-- Ambient coordinates *after* deleting the collision blocks. -/
abbrev Specified (I W : Type*) := {p : I × I // p.1 ≠ p.2} × W × W

variable {I W F K : Type*} [Field F] [Field K] {n t : ℕ}

def project (φ : F →+* K) (T : I → I → W → W → F) (z : Specified I W) :=
  φ (T z.1.1.1 z.1.1.2 z.2.1 z.2.2)

def projectedWords (a b : Fin t → I → K) (c d : Fin t → W → K)
    (z : Specified I W) := ∑ l, a l z.1.1.1 * b l z.1.1.2 * c l z.2.1 * d l z.2.2

/-- Membership in the Zariski closure by its defining equations. There are
no indeterminates for unspecified entries, even inside the polynomials. -/
def BorderAt (T : I → I → W → W → F) (t : ℕ) : Prop :=
  ∀ p : MvPolynomial (Specified I W) (AlgebraicClosure F),
    (∀ (a b : Fin t → I → AlgebraicClosure F) (c d : Fin t → W → AlgebraicClosure F),
      eval (projectedWords a b c d) p = 0) →
    eval (project (algebraMap F (AlgebraicClosure F)) T) p = 0

theorem border_of_words (T : I → I → W → W → F) (a b : Fin t → I → F)
    (c d : Fin t → W → F) (h : ∀ i j, i ≠ j → ∀ u v,
      T i j u v = ∑ l, a l i * b l j * c l u * d l v) : BorderAt T t := by
  intro p hp
  let φ := algebraMap F (AlgebraicClosure F)
  have e : project φ T = projectedWords (fun l i => φ (a l i)) (fun l i => φ (b l i))
      (fun l u => φ (c l u)) (fun l v => φ (d l v)) := by
    funext z
    rcases z with ⟨⟨⟨i,j⟩,hij⟩,u,v⟩
    simp only [project,projectedWords,h i j hij,map_sum,map_mul]
  rw [e]
  exact hp _ _ _ _

/-- Restriction of private sides commutes with taking projected closure,
including restrictions that discard an arbitrary number of added blocks. -/
theorem BorderAt.restrict {T : I → I → W → W → F} (h : BorderAt T t)
    {V : Type*} (s : V → W) : BorderAt (fun i j u v => T i j (s u) (s v)) t := by
  intro p hp
  let f : Specified I V → Specified I W := fun z => (z.1,s z.2.1,s z.2.2)
  have ren (g : Specified I W → AlgebraicClosure F) :
      eval g (rename f p) = eval (g ∘ f) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X a i ha => simp [ha]
  have he := h (rename f p) (fun a b c d => (ren _).trans
    (hp a b (fun l u => c l (s u)) (fun l v => d l (s v))))
  rw [ren] at he
  exact he

def entry (z : Specified I W → K) (i j : I) (u v : W) : K :=
  if h : i ≠ j then z (⟨(i,j),h⟩,u,v) else 0

def alt (z : Specified I W → K) : Matrix (W × I) (W × I) K :=
  Matrix.of fun x y => entry z x.2 y.2 x.1 y.1 - entry z y.2 x.2 x.1 y.1

private def coord (i j : I) (u v : W) : MvPolynomial (Specified I W) K :=
  if h : i ≠ j then X (⟨(i,j),h⟩,u,v) else 0

private theorem eval_coord (z : Specified I W → K) (i j : I) (u v : W) :
    eval z (coord i j u v) = entry z i j u v := by
  by_cases h : i = j <;> simp [entry,coord,h]

section Matrix
variable [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- A determinant with a fixed affine offset suffices. The offset costs its
factorization width, avoiding any choice of a minor on the projected locus. -/
theorem border_obstruction (T : I → I → W → W → F) (h : BorderAt T t)
    {J : Type*} [Fintype J] (P : Matrix (W × I) J (AlgebraicClosure F))
    (Q : Matrix J (W × I) (AlgebraicClosure F))
    (hn : (P * Q - alt (project (algebraMap F (AlgebraicClosure F)) T)).det ≠ 0) :
    Fintype.card W * Fintype.card I ≤ 2*t + Fintype.card J := by
  let M : Matrix (W × I) (W × I) (MvPolynomial (Specified I W) (AlgebraicClosure F)) :=
    Matrix.of fun x y => C ((P * Q) x y) -
      (coord x.2 y.2 x.1 y.1 - coord y.2 x.2 x.1 y.1)
  have he (z : Specified I W → AlgebraicClosure F) :
      eval z M.det = (P * Q - alt z).det := by
    simp only [Matrix.det_apply',map_sum,map_mul,map_prod,map_intCast,M,of_apply,
      map_sub,eval_C,eval_coord,Matrix.sub_apply,alt]
  by_contra! bad
  apply hn
  rw [← he]
  apply h
  intro a b c d
  rw [he]
  let L (p : Fin t → I → AlgebraicClosure F) : Matrix (W × I) (Fin t) (AlgebraicClosure F) :=
    Matrix.of fun x l => p l x.2 * c l x.1
  let R (p : Fin t → I → AlgebraicClosure F) : Matrix (Fin t) (W × I) (AlgebraicClosure F) :=
    Matrix.of fun l y => p l y.2 * d l y.1
  have eq : alt (projectedWords a b c d) = L a * R b - L b * R a := by
    ext ⟨u,i⟩ ⟨v,j⟩
    simp only [alt,of_apply,Matrix.sub_apply,Matrix.mul_apply,L,R,← Finset.sum_sub_distrib]
    by_cases hij : i = j
    · subst j
      rw [sub_self]
      exact (Finset.sum_eq_zero (fun _ _ => sub_eq_zero.mpr (by ac_rfl))).symm
    · simp only [entry,dite_eq_left hij,dite_eq_left (Ne.symm hij),projectedWords,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      congr 1 <;> ac_rfl
  let U := fromCols (fromCols (L b) (-(L a))) P
  let V := fromRows (fromRows (R a) (R b)) Q
  have factor : P * Q - alt (projectedWords a b c d) = U * V := by
    rw [eq]
    simp only [U,V,fromCols_mul_fromRows,Matrix.neg_mul,← sub_eq_add_neg]
    rw [sub_eq_add_neg,neg_sub,add_comm]
  rw [factor]
  by_contra ne
  have bound := (rank_mul_le_left U V).trans (rank_le_card_width U)
  rw [rank_of_det_ne_zero ne,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_fin] at bound
  omega

/-- Offset by the two stack products. On the input, this leaves exactly the
block diagonal of commutators, whereas every projected pure sum still gives
a short factorization after the offset. -/
theorem border_lower (A B : I → Matrix W W F)
    (hc : ∀ i j, i ≠ j → Commute (A i) (B j))
    (hs : ∀ i, (A i * B i - B i * A i)^2 = -1)
    (h : BorderAt (fun i j u v => (A i * B j) u v) t) :
    Fintype.card W * Fintype.card I ≤ 2*t + 2*Fintype.card W := by
  let φ := algebraMap F (AlgebraicClosure F)
  let L (M : I → Matrix W W F) : Matrix (W × I) W (AlgebraicClosure F) :=
    Matrix.of fun x v => φ (M x.2 x.1 v)
  let R (M : I → Matrix W W F) : Matrix W (W × I) (AlgebraicClosure F) :=
    Matrix.of fun u y => φ (M y.2 u y.1)
  let P := fromCols (L A) (-(L B))
  let Q := fromRows (R B) (R A)
  have prod (M N : I → Matrix W W F) (i j : I) (u v : W) :
      (L M * R N) (u,i) (v,j) = φ ((M i * N j) u v) := by
    simp only [L,R,Matrix.mul_apply,of_apply,map_sum,map_mul]
  let D (i : I) := (A i * B i - B i * A i).map φ
  have sqD : D ^ 2 = -1 := by
    funext i
    change D i ^ 2 = -1
    ext u v
    have he := congrArg (fun M : Matrix W W F => φ (M u v)) (hs i)
    simpa only [D,sq,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,Matrix.neg_apply,
      map_neg,Matrix.one_apply,apply_ite φ,map_one,map_zero] using he
  rw [two_mul (Fintype.card W),← Fintype.card_sum]
  apply border_obstruction _ h P Q
  have offset : P * Q - alt (project φ (fun i j u v => (A i * B j) u v)) = blockDiagonal D := by
    simp only [P,Q,fromCols_mul_fromRows,Matrix.neg_mul,← sub_eq_add_neg]
    ext ⟨u,i⟩ ⟨v,j⟩
    simp only [Matrix.sub_apply,prod,alt,of_apply]
    by_cases hij : i = j
    · subst j
      rw [sub_self,sub_zero,blockDiagonal_apply_eq]
      simp [D]
    · rw [blockDiagonal_apply_ne _ _ _ hij]
      simp only [entry,dite_eq_left hij,dite_eq_left (Ne.symm hij),project,
        (hc j i (Ne.symm hij)).eq,sub_self]
  rw [offset]
  have inv : blockDiagonal D * (-blockDiagonal D) = 1 := by
    rw [Matrix.mul_neg,← sq,← blockDiagonal_pow,sqD,blockDiagonal_neg,blockDiagonal_one,neg_neg]
  have det := congrArg Matrix.det inv
  rw [det_mul,det_one] at det
  exact left_ne_zero_of_mul (det.trans_ne one_ne_zero)

end Matrix

theorem exists_border (T : Array4 n F) : ∃ t, BorderAt T t := by
  obtain ⟨t,a,b,c,d,h⟩ := outside T
  exact ⟨t,border_of_words T a b c d h⟩

def borderRank (T : Array4 n F) := Nat.find (exists_border T)

theorem border_spec (T : Array4 n F) : BorderAt T (borderRank T) :=
  Nat.find_spec (exists_border T)

theorem border_le_essential (T : Array4 n F) : borderRank T ≤ essentialRank T := by
  obtain ⟨a,b,c,d,h⟩ := essential_spec T
  exact Nat.find_min' (exists_border T) (border_of_words T a b c d h)

/-- The original order-four separation also holds after projection and
Zariski closure, with no limits assumed at the missing coordinates. -/
theorem border_separation (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    ∃ T : Array4 n F, 0 < disjointRank T ∧ disjointRank T ≤ 4 ^ n ∧
      n * 4 ^ n ≤ 2 * borderRank T + 2 * 4 ^ n ∧ borderRank T ≤ essentialRank T := by
  obtain ⟨A,B,w,hc,hs,hone,hcut⟩ := Sites.exists_cut_sites (F := F) (n := n)
  let T : Array4 n F := fun i j u v => (A i * B j) u v
  have card : Fintype.card (SiteWord n) = 4 ^ n := by simp [SiteWord]
  refine ⟨T,?_,?_,?_,border_le_essential T⟩
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have hx := disjoint_spec T {i} {j} (Set.disjoint_singleton.mpr hij)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hx
    obtain ⟨a,b,c,d,he⟩ := hx
    have bad := he i j ⟨rfl,rfl⟩ (fun _ => 1) (fun _ => 1)
    simp [T,hone i j hij] at bad
  · rw [← card]
    apply Nat.find_min' (boxes T)
    intro X Y hxy
    obtain ⟨C,D,_,he⟩ := hcut X
    let e := (Fintype.equivFin (SiteWord n)).symm
    refine ⟨fun l => w (e l), fun l => w (e l), fun l u => C u (e l),
      fun l v => D (e l) v, ?_⟩
    intro i j h u v
    exact (he i h.1 j (hxy.notMem_of_mem_right h.2) u v).trans
      (Equiv.sum_comp e (fun l => w l i * w l j * C u l * D l v)).symm
  · simpa only [Fintype.card_fin,card,Nat.mul_comm (4 ^ n) n] using
      border_lower A B hc hs (border_spec T)

end PureWords
end
