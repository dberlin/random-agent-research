module
public import FacetCircuits
public import FacetListing
import Mathlib.Tactic.Linarith

@[expose] public section
namespace CorrelationFacets
open Uniform

/-- Nonnegative polynomial bounds over the input length. No degree or
    coefficients may depend on the input, including its length. -/
inductive Poly : (ℕ → ℕ) → Prop where
  | var : Poly fun n => n
  | const (c : ℕ) : Poly fun _ => c
  | add {f g} : Poly f → Poly g → Poly fun n => f n + g n
  | mul {f g} : Poly f → Poly g → Poly fun n => f n * g n
  | pow {f} (d : ℕ) : Poly f → Poly fun n => f n ^ d

theorem Poly.compose {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f (g n)) := by
  induction hf with
  | var => exact hg
  | const c => exact .const c
  | add _ _ hf hg => exact .add hf hg
  | mul _ _ hf hg => exact .mul hf hg
  | pow d _ hf => exact .pow d hf

theorem layout_poly (M : Generator) : Poly (lastGate M) :=
  .pow M.layoutExponent (.add .var (.const 2))

theorem generation_poly (M : Generator) : Poly (generationTime M) :=
  .add (.mul (.const 3) (.add (.add .var (layout_poly M)) (.const 1)))
    (.pow M.generationExponent (.add .var (.const 2)))

theorem compile_poly (M : Generator) : Poly (compileBudget M) := by
  have h := layout_poly M
  exact .add (.mul (.add h (.const 1)) (.add (.add (.add (.mul (.const 2) .var)
    (.mul (.const 2) h)) (.mul (.const 3) (generation_poly M))) (.const 3)))
    (.mul (.const 12) (.add h (.const 2)))

theorem nodes_poly : Poly nodesBudget := .add (.mul (.const 2) .var) (.const 16)
theorem bits_poly : Poly bitsBudget :=
  .add (.const 2) (.add nodes_poly (.mul nodes_poly nodes_poly))
theorem coeff_poly : Poly coeffBudget := .add (.pow 2 (.add bits_poly (.const 1))) (.const 1)
theorem word_poly : Poly wordBudget :=
  .mul (.add coeff_poly (.const 1)) (.add (.mul (.const 4) .var) (.const 24))
theorem print_poly : Poly printBudget :=
  .add (.pow 2 (.add (.mul bits_poly bits_poly) (.const 1)))
    (.mul coeff_poly (.mul (.const 2) (.add word_poly (.const 2))))
theorem time_poly : Poly timeBudget :=
  .add (.add (.add (.add .var (.pow 2 nodes_poly))
    (.mul (.mul nodes_poly nodes_poly) (.add (.add (.const 1) nodes_poly) (.mul nodes_poly nodes_poly))))
    coeff_poly) (.mul (.const 2) (.pow 2 coeff_poly))

namespace Uniform

/-- Fixing the input bits leaves only the witness gates free. -/
def instanceOf (M : Generator) {n : ℕ} (x : Fin n → Bool) := tseitin (circuit M n) x

def circuitRecords (M N : Generator) (n : ℕ) :=
  (lastGate M n + 2)*3 + (lastGate M n + 2)*3*3 + (lastGate N n + 2)*3 + (lastGate N n + 2)*3*3 + 2

theorem records_poly (M N : Generator) : Poly (circuitRecords M N) := by
  have hM := Poly.mul (Poly.add (layout_poly M) (.const 2)) (.const 3)
  have hN := Poly.mul (Poly.add (layout_poly N) (.const 2)) (.const 3)
  exact .add (.add (.add (.add hM (.mul hM (.const 3))) hN) (.mul hN (.const 3))) (.const 2)

/-- One polynomial dominates the word operations, number of explicit
    coefficients and coefficient widths of both reductions. -/
def budget (M N : Generator) (n : ℕ) :=
  compileBudget M n + compileBudget N n + timeBudget (circuitRecords M N n) +
  printBudget (circuitRecords M N n) +
  coeffBudget (circuitRecords M N n) + wordBudget (circuitRecords M N n)

theorem budget_poly (M N : Generator) : Poly (budget M N) :=
  .add (.add (.add (.add (.add (compile_poly M) (compile_poly N)) (time_poly.compose (records_poly M N)))
    (print_poly.compose (records_poly M N))) (coeff_poly.compose (records_poly M N)))
    (word_poly.compose (records_poly M N))

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

/-- The reductions are fixed algorithms applied to the two finite generator
    tables; the polynomial bounds cover even NO instances. -/
def Reduces (L : Language) (M N : Generator) (p : ℕ → ℕ) :=
  ∀ n (x : Fin n → Bool),
  let F := instanceOf M x
  let G := instanceOf N x
  (2 ≤ threshold F G ∧ ∀ i, (reduce .correlation F G).den i = 1 ∧
    Six (threshold F G) ((reduce .correlation F G).num i)) ∧
  ∀ t : Geometry,
    (L n x ↔ Recognize t (reduce t F G)) ∧
    Printed (outputList F G) (wordBudget (records F G)) (reduce t F G) ∧
    compileWork M n x + compileWork N n x + reductionWork t F G +
      printWork (outputList F G) (wordBudget (records F G)) (reduce t F G) ≤ p n ∧
    dim (Output F G) ≤ p n ∧ InputFits (p n) (reduce t F G)

theorem hardness (L : Language) (h : DP L) : ∃ M N p, Poly p ∧ Reduces L M N p := by
  obtain ⟨P,Q,⟨M,hM⟩,⟨N,hN⟩,hL⟩ := h
  refine ⟨M,N,budget M N,budget_poly M N,?_⟩
  intro n x
  let F := instanceOf M x
  let G := instanceOf N x
  have hr : records F G = circuitRecords M N n := rfl
  refine ⟨coefficient_restriction F G,fun t => ⟨?_,(dense_output t F G).1,?_,?_,?_⟩⟩
  · exact (hL n x).trans (((hM n x).trans (tseitin_iff _ _).symm).and
      (not_congr ((hN n x).trans (tseitin_iff _ _).symm)) |>.trans (reduction_iff t F G).symm)
  · have hwork := reduction_work t F G
    have hprint := (dense_output t F G).2
    rw [hr] at hwork
    have hprint' : printWork (outputList F G) (wordBudget (records F G)) (reduce t F G) ≤
        printBudget (circuitRecords M N n) := hprint
    unfold budget
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (compile_bound M n x) (compile_bound N n x)) hwork) hprint').trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · have hd := output_bound F G
    rw [hr] at hd
    exact hd.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · have hw : wordBudget (records F G) ≤ budget M N n := by
      rw [hr]; exact Nat.le_add_left _ _
    intro i
    exact ⟨((output_width t F G) i).1.weaken hw,((output_width t F G) i).2.weaken hw⟩

end Uniform

/-- Row bits, one-hot pivot, and signed binary scaled inverse and scale.
    Signed entries `Fits b` require at most b+2 bits. -/
def witnessBits (X : Type) [Fintype X] :=
  dim X * Fintype.card X + dim X + (dim X ^ 2 + 1) * (dim X ^ 2 + 2)

def witnessBudget (d : ℕ) := d*d + d + (d^2 + 1) * (d^2 + 2)

theorem witness_bound (X : Type) [Fintype X] : witnessBits X ≤ witnessBudget (dim X) := by
  have hd : Fintype.card X ≤ dim X := by rw [dimension]; omega
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _) _

section Precision
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Every intermediate value, including every partial sum or product
    for every possible evaluation order, fits the same register width. -/
def Expr.bounded (t : Geometry) (h : Binary X) (w : Guess X) (u : ℕ) : Expr X → Prop
  | .load r => Fits u (r.get t h w)
  | .times a b => a.bounded t h w u ∧ b.bounded t h w u ∧ Fits u (a.val t h w * b.val t h w)
  | .sum f => (∀ i, (f i).bounded t h w u) ∧ ∀ s : Finset (Col X), Fits u (∑ i ∈ s, (f i).val t h w)
  | .prod f => (∀ i, (f i).bounded t h w u) ∧ ∀ s : Finset (Col X), Fits u (∏ i ∈ s, (f i).val t h w)

def Check.bounded (t : Geometry) (h : Binary X) (w : Guess X) (u : ℕ) : Check X → Prop
  | .equal a b => a.bounded t h w u ∧ b.bounded t h w u
  | .negative a => a.bounded t h w u
  | .not a => a.bounded t h w u
  | .and a b => a.bounded t h w u ∧ b.bounded t h w u
  | .all f => ∀ i, (f i).bounded t h w u

omit [DecidableEq X] in
private theorem child_cost (s : Col X → ℕ) (i : Col X) : s i ≤ ∑ j, (s j + 1) :=
  (Nat.le_succ _).trans (single_le_sum (f := fun j => s j + 1) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem expr_bounded (t : Geometry) {h : Binary X} {b : ℕ} (hb : InputFits b h)
    {w : Guess X} (hw : w.legal) (a : Expr X) {k : ℕ} (hk : a.work ≤ k) :
    a.bounded t h w (k * (b + dim X ^ 2 + 1)) := by
  induction a with
  | load r => exact (verifier_width t hb hw (.load r)).weaken (Nat.mul_le_mul_right _ hk)
  | times a c ha hc =>
    have hv := (verifier_width t hb hw (.times a c)).weaken (Nat.mul_le_mul_right _ hk)
    rw [Expr.work] at hk
    exact ⟨ha (by omega),hc (by omega),hv⟩
  | sum f ih =>
    rw [Expr.work] at hk
    refine ⟨fun i => ih i ((child_cost (fun j => (f j).work) i).trans hk),fun s => ?_⟩
    have hv := fold_width s (fun i => (f i).val t h w) (fun i => (f i).work) _
      (by omega) (fun i => verifier_width t hb hw (f i))
    exact hv.1.weaken (Nat.mul_le_mul_right _ ((sum_le_sum_of_subset (subset_univ s)).trans hk))
  | prod f ih =>
    rw [Expr.work] at hk
    refine ⟨fun i => ih i ((child_cost (fun j => (f j).work) i).trans hk),fun s => ?_⟩
    have hv := fold_width s (fun i => (f i).val t h w) (fun i => (f i).work) _
      (by omega) (fun i => verifier_width t hb hw (f i))
    exact hv.2.weaken (Nat.mul_le_mul_right _ ((sum_le_sum_of_subset (subset_univ s)).trans hk))

theorem check_bounded (t : Geometry) {h : Binary X} {b : ℕ} (hb : InputFits b h)
    {w : Guess X} (hw : w.legal) (a : Check X) {k : ℕ} (hk : a.work ≤ k) :
    a.bounded t h w (k * (b + dim X ^ 2 + 1)) := by
  induction a with
  | equal a c =>
    rw [Check.work] at hk
    exact ⟨expr_bounded t hb hw _ (by omega),expr_bounded t hb hw _ (by omega)⟩
  | negative a =>
    rw [Check.work] at hk
    exact expr_bounded t hb hw _ (by omega)
  | not a ha =>
    rw [Check.work] at hk
    exact ha (by omega)
  | and a c ha hc =>
    rw [Check.work] at hk
    exact ⟨ha (by omega),hc (by omega)⟩
  | all f ih =>
    rw [Check.work] at hk
    exact fun i => ih i ((child_cost (fun j => (f j).work) i).trans hk)

end Precision

/-- The two input-independent verifier templates are uniformly generated
    by fixed nested loops over explicit coordinates. `b` bounds the
    largest numerator/denominator width, not its numerical value. -/
def BinaryMembership (t : Geometry) :=
  ∀ (X : Type) [DecidableEq X] [Fintype X],
    witnessBits X ≤ witnessBudget (dim X) ∧
    (spanning X).work = 6 * dim X ^ 3 + 8 * dim X ^ 2 + 10 * dim X + 8 ∧
    (violating X).work = 2 * dim X ^ 2 + 5 * dim X + 1 ∧
    ∀ h : Binary X,
      (Recognize t h ↔ Accept t h (spanning X) ∧ ¬ Accept t h (violating X)) ∧
      ∀ b, InputFits b h → ∀ w : Guess X, w.legal →
        (spanning X).bounded t h w ((spanning X).work * (b + dim X ^ 2 + 1)) ∧
        (violating X).bounded t h w ((violating X).work * (b + dim X ^ 2 + 1))

theorem binary_membership (t : Geometry) : BinaryMembership t := by
  intro X _ _
  exact ⟨witness_bound X,(verifier_work X).1,(verifier_work X).2,
    fun h => ⟨membership t h,fun _ hb _ hw =>
      ⟨check_bounded t hb hw _ le_rfl,check_bounded t hb hw _ le_rfl⟩⟩⟩

section Restricted

variable {X : Type} [Fintype X] [DecidableEq X]

/-- If K is not supplied, try 2 and invert each possible nonconstant
    letter at every coordinate. -/
def candidates (L : OrderList X) (f : Form X ℤ) :=
  2 :: (columns L).flatMap (fun i => [f i, f i + 1, 1 - f i])

def alphabetCheck (L : OrderList X) (f : Form X ℤ) : Bool :=
  (candidates L f).any fun k => decide (2 ≤ k) &&
    (columns L).all (fun i => @decide (Six k (f i)) (by unfold Six; infer_instance))

theorem alphabet_iff (L : OrderList X) (f : Form X ℤ) :
    alphabetCheck L f = true ↔ ∃ k : ℤ, 2 ≤ k ∧ ∀ i, Six k (f i) := by
  simp only [alphabetCheck,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨k,_,hk,h⟩; exact ⟨k,hk,fun i => h i (columns_complete L i)⟩
  · rintro ⟨k,hk,h⟩
    by_cases he : ∀ i, f i = 0 ∨ f i = 1 ∨ f i = -1
    · refine ⟨2,by simp [candidates],by decide,fun i _ => ?_⟩
      have := he i; unfold Six; omega
    push Not at he
    obtain ⟨i,h0,h1,hn⟩ := he
    refine ⟨k,List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i,columns_complete L i,?_⟩)),
      hk,fun j _ => h j⟩
    have hi := h i; unfold Six at hi; simp; omega

theorem candidate_count (L : OrderList X) (f : Form X ℤ) :
    (candidates L f).length = dim X * 3 + 1 := by
  have h (l : List (Col X)) :
      (l.flatMap (fun i => [f i, f i + 1, 1 - f i])).length = l.length * 3 := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.flatMap_cons,List.length_append,ih]; simp; omega
  rw [candidates,List.length_cons,h,columns_size]

/-- The restriction can be recognized as a language, not just a promise.
    After at most (3d+1)d six-letter tests, the same two verifiers apply. -/
theorem restricted_membership (L : OrderList X) (f : Form X ℤ) :
    ((∃ k : ℤ, 2 ≤ k ∧ ∀ i, Six k (f i)) ∧ Facet cor f) ↔
      (alphabetCheck L f = true ∧ Accept .correlation (integral f) (spanning X)) ∧
        ¬ Accept .correlation (integral f) (violating X) := by
  rw [and_assoc,alphabet_iff,← membership,Recognize,clear_integral]
  rfl

end Restricted

/-- Recognition for COR and CUT. Upper bound: existential signed-binary
    checkers and their difference. Lower bound: every pair of polynomial
    uniform NAND verifiers, not a postulate about a complete source. -/
theorem facet_recognition_dp_complete :
    (∀ t, BinaryMembership t) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X] (L : OrderList X) (f : Form X ℤ),
      (candidates L f).length = dim X * 3 + 1 ∧
      (((∃ k : ℤ, 2 ≤ k ∧ ∀ i, Six k (f i)) ∧ Facet cor f) ↔
        (alphabetCheck L f = true ∧ Accept .correlation (integral f) (spanning X)) ∧
        ¬ Accept .correlation (integral f) (violating X))) ∧
    (∀ L : Language, DP L → ∃ M N p, Poly p ∧ Reduces L M N p) :=
  ⟨binary_membership,fun _ _ _ L f => ⟨candidate_count L f, restricted_membership L f⟩,hardness⟩

#print axioms Uniform.generation_slack
#print axioms generation_poly
#print axioms Uniform.hardness
#print axioms binary_membership
#print axioms facet_recognition_dp_complete
#print axioms rational_recognition
#print axioms integral_basis
#print axioms list_integral_basis
#print axioms graph_reduction
#print axioms facet_iff
#print axioms cut_facet_iff
end CorrelationFacets
