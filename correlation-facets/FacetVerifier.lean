module
public import FacetCut
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace CorrelationFacets
open Finset Matrix

variable {X : Type} [DecidableEq X] [Fintype X]

/-- Explicit dense signed binary numerator / positive binary denominator pairs.
    There is no common-denominator or integrality promise on the input. -/
structure Binary (X : Type) where
  num : Form X ℤ
  den : Form X ℤ
  pos : ∀ i, 0 < den i

def integral (f : Form X ℤ) : Binary X := ⟨f,fun _ => 1,fun _ => by decide⟩

def Binary.rat (h : Binary X) (i : Col X) : ℚ := h.num i / (h.den i : ℚ)

def clearDen (h : Binary X) : Form X ℤ := fun i =>
  h.num i * ∏ j, if j = i then 1 else h.den j

@[simp] theorem clear_integral (f : Form X ℤ) : clearDen (integral f) = f := by
  funext i; simp [clearDen,integral]

theorem clear_rat (h : Binary X) (i : Col X) :
    (clearDen h i : ℚ) = (∏ j, (h.den j : ℚ)) * h.rat i := by
  have hprod : (∏ j, if j = i then (1 : ℤ) else h.den j) = ∏ j ∈ univ.erase i, h.den j := by
    rw [← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl,one_mul]
    exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  have hn : (h.den i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (h.pos i).ne'
  rw [clearDen,hprod,Int.cast_mul,Int.cast_prod,Binary.rat,
    ← prod_erase_mul _ (fun j => (h.den j : ℚ)) (mem_univ i),← mul_div_assoc,eq_div_iff hn]
  ring

def dim (X : Type) [Fintype X] := Fintype.card (Col X)

theorem dim_bound (X : Type) [Fintype X] : dim X ≤ (Fintype.card X + 1)^2 + 1 := by
  unfold dim; rw [Fintype.card_option]
  have h := card_sym2 (univ : Finset X)
  rw [sym2_univ,card_univ,card_univ,Nat.choose_two_right] at h
  rw [h,Nat.add_sub_cancel,pow_two]
  exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))) _

theorem dimension (X : Type) [Fintype X] :
    dim X = Fintype.card X + (Fintype.card X).choose 2 + 1 := by
  have h := card_sym2 (univ : Finset X)
  rw [sym2_univ,card_univ,card_univ,Nat.choose_succ_succ,Nat.choose_one_right] at h
  rw [dim,Fintype.card_option,h]

/-- Rank certificate: the scaled inverse and its nonzero multiplier fit in
    d²+2 signed bits per entry. The verifier never evaluates a determinant. -/
def Fits (b : ℕ) (z : ℤ) := z.natAbs ≤ 2^b

theorem det_bound {I : Type} [DecidableEq I] [Fintype I] (M : Matrix I I ℤ)
    (h : ∀ i j, M i j = 0 ∨ M i j = 1) : Fits (Fintype.card I ^ 2) M.det := by
  have hp (σ : Equiv.Perm I) : |Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤ (1 : ℤ) := by
    have hp' (s : Finset I) : (∏ i ∈ s, M (σ i) i) = 0 ∨ (∏ i ∈ s, M (σ i) i) = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi]; rcases h (σ i) i with he|he <;> simp [he,ih]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;>
      rcases hp' univ with hp|hp <;> simp [he,hp]
  have hu : |M.det| ≤ ((Fintype.card I).factorial : ℤ) := by
    rw [det_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 (fun σ _ => hp σ)).trans ?_)
    simp [Fintype.card_perm]
  unfold Fits
  have h1 : M.det.natAbs ≤ (Fintype.card I).factorial := by
    rw [← Int.natCast_natAbs] at hu; exact_mod_cast hu
  apply h1.trans
  refine (Nat.factorial_le_pow _).trans ?_
  rw [pow_two,Nat.pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem adj_bound {I : Type} [DecidableEq I] [Fintype I] (M : Matrix I I ℤ)
    (h : ∀ i j, M i j = 0 ∨ M i j = 1) (i j : I) :
    Fits (Fintype.card I ^ 2) (M.adjugate i j) := by
  rw [adjugate_apply]
  apply det_bound; intro a b
  rw [updateRow_apply,Pi.single_apply]; split_ifs <;> first | simp | exact h _ _

inductive Geometry | correlation | cut

def Geometry.row (t : Geometry) : Finset X → Form X ℤ :=
  match t with | .correlation => cor | .cut => CorrelationFacets.cut

theorem Geometry.binary (t : Geometry) (S : Finset X) (i : Col X) :
    t.row S i = 0 ∨ t.row S i = 1 := by
  cases t
  · exact cor_binary S i
  · exact cut_binary S i

/-- Addressing a single coordinate requires at most two row-bit probes.
    In particular the verifier does not have to multiply by a dense CUT
    matrix to read an entry. -/
def probe (t : Geometry) (S : Finset X) (i j : X) : ℤ :=
  match t with
  | .correlation => if i ∈ S ∧ j ∈ S then 1 else 0
  | .cut => if i = j then (if i ∈ S then 1 else 0)
      else if (i ∈ S) ≠ (j ∈ S) then 1 else 0

omit [Fintype X] in
theorem probe_symm (t : Geometry) (S : Finset X) (i j : X) : probe t S i j = probe t S j i := by
  cases t
  · simp only [probe,and_comm]
  · by_cases h : i = j
    · subst j; rfl
    simp only [probe,ite_eq_right h,ite_eq_right (Ne.symm h),ne_comm]

def readRow (t : Geometry) (S : Finset X) : Form X ℤ
  | none => 1
  | some e => Sym2.lift ⟨probe t S,probe_symm t S⟩ e

theorem readRow_eq (t : Geometry) (S : Finset X) : readRow t S = t.row S := by
  funext i
  cases i with
  | none =>
    cases t
    · rfl
    · change 1 = (cor S ᵥ* changeCoords 1 2) none
      rw [change_const]; rfl
  | some e =>
    induction e using Sym2.ind with
    | _ i j =>
      change probe t S i j = _
      cases t
      · simp only [probe,Geometry.row,cor,Finset.mk_mem_sym2_iff]
      · exact (cut_edge S i j).symm

def Recognize (t : Geometry) (h : Binary X) := Facet t.row (clearDen h)

/-- Direct rank semantics on the supplied rational coefficients. -/
theorem rational_recognition (t : Geometry) (h : Binary X) :
    Recognize t h ↔ h.rat ≠ 0 ∧
      (∀ S, 0 ≤ ∑ i, (t.row S i : ℚ) * h.rat i) ∧
      ∃ (r : Col X → Finset X) (p : Col X),
        (∀ i, i ≠ p → ∑ j, (t.row (r i) j : ℚ) * h.rat j = 0) ∧
        (Matrix.of (fun i => t.row (r i))).det ≠ 0 := by
  have hp : 0 < ∏ j, (h.den j : ℚ) := prod_pos (fun j _ => Int.cast_pos.mpr (h.pos j))
  have hz : clearDen h = 0 ↔ h.rat = 0 := by
    simp only [funext_iff,Pi.zero_apply,← Int.cast_eq_zero (α := ℚ) (n := clearDen h _),
      clear_rat,mul_eq_zero,hp.ne',false_or]
  have he (S : Finset X) : ((t.row S ⬝ᵥ clearDen h : ℤ) : ℚ) =
      (∏ j, (h.den j : ℚ)) * ∑ i, (t.row S i : ℚ) * h.rat i := by
    simp only [dotProduct,Int.cast_sum,Int.cast_mul,clear_rat,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hn (S : Finset X) : 0 ≤ t.row S ⬝ᵥ clearDen h ↔ 0 ≤ ∑ i, (t.row S i : ℚ) * h.rat i := by
    rw [← Int.cast_nonneg_iff (R := ℚ),he,mul_nonneg_iff_of_pos_left hp]
  have heq (S : Finset X) : t.row S ⬝ᵥ clearDen h = 0 ↔ ∑ i, (t.row S i : ℚ) * h.rat i = 0 := by
    rw [← Int.cast_eq_zero (α := ℚ),he,mul_eq_zero,or_iff_right hp.ne']
  simp only [Recognize,Facet,ne_eq,hz,hn,heq]

structure Guess (X : Type) where
  rows : Col X → Finset X
  pivot : Col X
  matrix : Matrix (Col X) (Col X) ℤ
  scale : ℤ

def Guess.legal (w : Guess X) := Fits (dim X ^ 2) w.scale ∧ ∀ i j, Fits (dim X ^ 2) (w.matrix i j)

/-- Signed arithmetic expression trees. Leaves are only indexed reads,
    equality bits and vertex bits (at most two membership probes). -/
inductive Read (X : Type) where
  | num (i : Col X) | den (i : Col X) | one | zero
  | bit (row col : Col X) | active (i : Col X)
  | inv (row col : Col X) | scale

def Read.get (t : Geometry) (h : Binary X) (w : Guess X) : Read X → ℤ
  | .num i => h.num i
  | .den i => h.den i
  | .one => 1
  | .zero => 0
  | .bit i j => readRow t (w.rows i) j
  | .active i => if i = w.pivot then 0 else 1
  | .inv i j => w.matrix i j
  | .scale => w.scale

inductive Expr (X : Type) where
  | load (r : Read X)
  | times (u v : Expr X)
  | sum (f : Col X → Expr X)
  | prod (f : Col X → Expr X)

def Expr.val (t : Geometry) (h : Binary X) (w : Guess X) : Expr X → ℤ
  | .load r => r.get t h w
  | .times a b => a.val t h w * b.val t h w
  | .sum f => ∑ i, (f i).val t h w
  | .prod f => ∏ i, (f i).val t h w

def Expr.work : Expr X → ℕ
  | .load _ => 1
  | .times a b => a.work + b.work + 1
  | .sum f | .prod f => ∑ i, ((f i).work + 1)

inductive Check (X : Type) where
  | equal (u v : Expr X) | negative (u : Expr X)
  | not (p : Check X) | and (p q : Check X) | all (f : Col X → Check X)

def Check.holds (t : Geometry) (h : Binary X) (w : Guess X) : Check X → Prop
  | .equal u v => u.val t h w = v.val t h w
  | .negative u => u.val t h w < 0
  | .not p => ¬ p.holds t h w
  | .and p q => p.holds t h w ∧ q.holds t h w
  | .all f => ∀ i, (f i).holds t h w

def Check.work : Check X → ℕ
  | .equal a b => a.work + b.work + 1
  | .negative a => a.work + 1
  | .not a => a.work + 1
  | .and a b => a.work + b.work + 1
  | .all f => ∑ i, ((f i).work + 1)

def dotCheck (i : Col X) : Expr X := .sum fun j => .times (.load (.bit i j))
  (.times (.load (.num j)) (.prod fun u => .load (if u = j then .one else .den u)))

def violating (X : Type) [DecidableEq X] : Check X := .negative (dotCheck none)

def spanning (X : Type) [DecidableEq X] : Check X :=
  .and (.not (.all fun i => .equal (.load (.num i)) (.load .zero)))
    (.and (.not (.equal (.load .scale) (.load .zero)))
      (.and (.all fun i => .equal (.times (.load (.active i)) (dotCheck i)) (.load .zero))
        (.all fun i => .all fun j => .equal
          (.sum fun k => .times (.load (.bit i k)) (.load (.inv k j)))
          (.load (if i = j then .scale else .zero)))))

def Accept (t : Geometry) (h : Binary X) (p : Check X) :=
  ∃ w : Guess X, w.legal ∧ p.holds t h w

theorem dotCheck_val (t : Geometry) (h : Binary X) (w : Guess X) (i : Col X) :
    (dotCheck i).val t h w = t.row (w.rows i) ⬝ᵥ clearDen h := by
  simp only [dotCheck,Expr.val,Read.get,readRow_eq,dotProduct,clearDen]
  exact sum_congr rfl fun j _ => congrArg (fun z => t.row (w.rows i) j * (h.num j * z))
    (prod_congr rfl fun k _ => by by_cases e : k = j <;> simp [e])

theorem violation_iff (t : Geometry) (h : Binary X) :
    ¬ Accept t h (violating X) ↔ ∀ S, 0 ≤ t.row S ⬝ᵥ clearDen h := by
  constructor
  · intro hn S
    let w : Guess X := ⟨fun _ => S,none,0,0⟩
    have hw : w.legal := by simp [Guess.legal,w,Fits]
    exact le_of_not_gt (fun hh => hn ⟨w,hw,by rw [violating,Check.holds,dotCheck_val]; exact hh⟩)
  · rintro hp ⟨w,_,hw⟩
    rw [violating,Check.holds,dotCheck_val] at hw
    exact not_lt_of_ge (hp _) hw

theorem spanning_iff (t : Geometry) (h : Binary X) (w : Guess X) :
    (spanning X).holds t h w ↔ clearDen h ≠ 0 ∧ w.scale ≠ 0 ∧
      (∀ i, i ≠ w.pivot → t.row (w.rows i) ⬝ᵥ clearDen h = 0) ∧
      Matrix.of (fun i => t.row (w.rows i)) * w.matrix = w.scale • (1 : Matrix (Col X) (Col X) ℤ) := by
  have hn : clearDen h = 0 ↔ ∀ i, h.num i = 0 := by
    have hp (i : Col X) : 0 < ∏ j, if j = i then 1 else h.den j := by
      apply prod_pos; intro j _; split <;> first | exact h.pos j | decide
    simp only [funext_iff,clearDen,Pi.zero_apply,mul_eq_zero,(hp _).ne',or_false]
  simp only [spanning,Check.holds,Expr.val,dotCheck_val,Read.get,readRow_eq,ne_eq,hn,← Matrix.ext_iff,
    Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  apply and_congr
  · apply forall_congr'; intro i; by_cases hi : i = w.pivot <;> simp [hi]
  · apply forall_congr'; intro i; apply forall_congr'; intro j
    by_cases he : i = j <;> simp [he]

theorem membership (t : Geometry) (h : Binary X) :
    Recognize t h ↔ Accept t h (spanning X) ∧ ¬ Accept t h (violating X) := by
  rw [violation_iff]
  constructor
  · rintro ⟨hn,hv,r,p,ht,hd⟩
    let M := Matrix.of (fun i => t.row (r i))
    let w : Guess X := ⟨r,p,M.adjugate,M.det⟩
    have hb (i j) : M i j = 0 ∨ M i j = 1 := t.binary _ _
    exact ⟨⟨w,⟨det_bound M hb,adj_bound M hb⟩,(spanning_iff t h w).mpr ⟨hn,hd,ht,mul_adjugate M⟩⟩,hv⟩
  · rintro ⟨⟨w,_,hw⟩,hv⟩
    obtain ⟨hn,hs,ht,hm⟩ := (spanning_iff t h w).mp hw
    refine ⟨hn,hv,w.rows,w.pivot,ht,?_⟩
    intro he
    have hdet := congrArg Matrix.det hm
    rw [det_mul,he,zero_mul,det_smul,det_one,mul_one] at hdet
    exact (pow_ne_zero _ hs) hdet.symm

/-- Operation counts include every indexed load, arithmetic operation,
    comparison and Boolean connective, with no short circuiting. -/
theorem verifier_work (X : Type) [DecidableEq X] [Fintype X] :
    (spanning X).work = 6 * dim X ^ 3 + 8 * dim X ^ 2 + 10 * dim X + 8 ∧
    (violating X).work = 2 * dim X ^ 2 + 5 * dim X + 1 := by
  simp only [spanning,violating,dotCheck,Check.work,Expr.work,sum_const,
    card_univ,smul_eq_mul,dim]
  constructor <;> ring

def InputFits (b : ℕ) (h : Binary X) := ∀ i, Fits b (h.num i) ∧ Fits b (h.den i)

theorem Fits.weaken {a b : ℕ} {z : ℤ} (h : Fits a z) (hab : a ≤ b) : Fits b z :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) hab)

theorem Fits.times {a b : ℕ} {x y : ℤ} (hx : Fits a x) (hy : Fits b y) :
    Fits (a+b) (x*y) := by
  rw [Fits,Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hx hy

theorem Fits.plus {a b : ℕ} {x y : ℤ} (hx : Fits a x) (hy : Fits b y) :
    Fits (a+b+1) (x+y) := by
  have hx' := hx.weaken (show a ≤ a+b by omega)
  have hy' := hy.weaken (show b ≤ a+b by omega)
  unfold Fits at *
  rw [pow_succ]; omega

theorem fold_width {I : Type} [DecidableEq I] (S : Finset I) (v : I → ℤ) (s : I → ℕ)
    (b : ℕ) (hb : 1 ≤ b) (h : ∀ i, Fits (s i * b) (v i)) :
    Fits ((∑ i ∈ S, (s i+1)) * b) (∑ i ∈ S, v i) ∧
    Fits ((∑ i ∈ S, (s i+1)) * b) (∏ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty => simp [Fits]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,prod_insert hi,Nat.add_mul,Nat.add_mul,one_mul]
    exact ⟨((h i).plus ih.1).weaken (by omega),((h i).times ih.2).weaken (by omega)⟩

omit [DecidableEq X] [Fintype X] in
theorem Fits.bit (b : ℕ) {z : ℤ} (hz : z = 0 ∨ z = 1) : Fits b z := by
  rcases hz with rfl|rfl <;> simp [Fits,Nat.one_le_two_pow]

/-- A uniform bound on *each* arithmetic subexpression, also on any
    partial sum/product by `fold_width`. Thus charging schoolbook bit
    operations, not unit-cost rational arithmetic, gives polynomial work. -/
theorem verifier_width (t : Geometry) {h : Binary X} {b : ℕ} (hb : InputFits b h)
    {w : Guess X} (hw : w.legal) (e : Expr X) :
    Fits (e.work * (b + dim X ^ 2 + 1)) (e.val t h w) := by
  induction e with
  | load r =>
    rw [Expr.work,one_mul,Expr.val]
    cases r with
    | num i => exact (hb i).1.weaken (by omega)
    | den i => exact (hb i).2.weaken (by omega)
    | inv i j => exact (hw.2 i j).weaken (by omega)
    | scale => exact hw.1.weaken (by omega)
    | bit i j => rw [Read.get,readRow_eq]; exact Fits.bit _ (t.binary _ _)
    | one => exact Fits.bit _ (Or.inr rfl)
    | zero => exact Fits.bit _ (Or.inl rfl)
    | active i => exact Fits.bit _ (by rw [Read.get]; split <;> simp)
  | times u v hu hv =>
    rw [Expr.work,Expr.val,Nat.add_mul,Nat.add_mul]
    exact (hu.times hv).weaken (by omega)
  | sum f ih =>
    exact (fold_width univ (fun i => (f i).val t h w) (fun i => (f i).work) _
      (by omega) ih).1
  | prod f ih =>
    exact (fold_width univ (fun i => (f i).val t h w) (fun i => (f i).work) _
      (by omega) ih).2

#print axioms verifier_width
#print axioms verifier_work
#print axioms rational_recognition
#print axioms membership
end CorrelationFacets
