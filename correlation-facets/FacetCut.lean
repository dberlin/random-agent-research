module
public import FacetRecognition
import Mathlib.Tactic.Ring

@[expose] public section
namespace CorrelationFacets
open Finset Matrix
variable {X : Type} [DecidableEq X] [Fintype X]

def diagCol (i : X) : Col X := some s(i,i)

def transCol (a b : ℤ) (i j : X) : Form X ℤ :=
  if i = j then Pi.single (diagCol i) a else
    Pi.single (diagCol i) 1 + Pi.single (diagCol j) 1 - Pi.single (some s(i,j)) b

omit [Fintype X] in
theorem transCol_symm (a b : ℤ) (i j : X) : transCol a b i j = transCol a b j i := by
  by_cases h : i = j
  · subst j; rfl
  simp only [transCol,ite_eq_right h,ite_eq_right (Ne.symm h)]
  rw [add_comm,Sym2.eq_swap (a := i) (b := j)]

def changeCoords (a b : ℤ) : Matrix (Col X) (Col X) ℤ := Matrix.of fun i j =>
  j.elim (Pi.single none a) (Sym2.lift ⟨transCol a b, transCol_symm a b⟩) i

theorem change_const (v : Form X ℤ) (a b : ℤ) :
    (v ᵥ* changeCoords a b) none = v none * a := dotProduct_single _ _ _

theorem change_diag (v : Form X ℤ) (a b : ℤ) (i : X) :
    (v ᵥ* changeCoords a b) (diagCol i) = v (diagCol i) * a := by
  change v ⬝ᵥ transCol a b i i = _
  simp only [transCol,ite_true,dotProduct_single]

theorem change_edge (v : Form X ℤ) (a b : ℤ) {i j : X} (h : i ≠ j) :
    (v ᵥ* changeCoords a b) (some s(i,j)) =
      v (diagCol i) + v (diagCol j) - v (some s(i,j)) * b := by
  change v ⬝ᵥ transCol a b i j = _
  simp only [transCol,ite_eq_right h,dotProduct_sub,dotProduct_add,dotProduct_single,mul_one]

theorem inverse_coords (a b : ℤ) (hab : a * b = 2) :
    (changeCoords a b : Matrix (Col X) (Col X) ℤ) * changeCoords b a = (2 : ℤ) • 1 := by
  have h (v : Form X ℤ) : v ᵥ* changeCoords a b ᵥ* changeCoords b a = (2 : ℤ) • v := by
    funext c
    simp only [Pi.smul_apply,smul_eq_mul]
    cases c with
    | none => rw [change_const,change_const,mul_assoc,hab,mul_comm]
    | some e =>
      induction e using Sym2.ind with
      | _ i j =>
        by_cases he : i = j
        · subst j
          change (v ᵥ* changeCoords a b ᵥ* changeCoords b a) (diagCol i) = _
          rw [change_diag,change_diag,mul_assoc,hab,mul_comm]; rfl
        · rw [change_edge _ _ _ he,change_edge _ _ _ he,change_diag,change_diag]
          rw [sub_mul,mul_assoc _ b a,mul_comm b a,hab]; ring
  ext i j
  change ((changeCoords a b : Matrix (Col X) (Col X) ℤ) i ᵥ* changeCoords b a) j = _
  have hi := h (Pi.single i 1)
  rw [single_one_vecMul] at hi
  simpa only [Matrix.smul_apply,Matrix.one_apply,Pi.smul_apply,Pi.single_apply,eq_comm] using! congrFun hi j

/-- Coordinates `ii` are the edges from the distinguished vertex. -/
def cut (S : Finset X) : Form X ℤ := cor S ᵥ* changeCoords 1 2

theorem cut_edge (S : Finset X) (i j : X) :
    cut S (some s(i,j)) = if i = j then (if i ∈ S then 1 else 0)
      else if (i ∈ S) ≠ (j ∈ S) then 1 else 0 := by
  by_cases h : i = j
  · subst j
    change (cor S ᵥ* changeCoords 1 2) (diagCol i) = _
    rw [change_diag]; simp [diagCol,cor]
  · rw [cut,change_edge _ _ _ h,ite_eq_right h]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [cor,diagCol,hi,hj]

theorem cut_binary (S : Finset X) (i : Col X) : cut S i = 0 ∨ cut S i = 1 := by
  cases i with
  | none => right; rw [cut,change_const]; rfl
  | some e =>
    induction e using Sym2.ind with
    | _ i j => rw [cut_edge]; split_ifs <;> simp

def toCut (h : Form X ℤ) := changeCoords 2 1 *ᵥ h

theorem cut_dot (S : Finset X) (h : Form X ℤ) : cut S ⬝ᵥ toCut h = 2 * (cor S ⬝ᵥ h) := by
  rw [cut,toCut,← dotProduct_mulVec,mulVec_mulVec,inverse_coords _ _ (by decide),
    smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]

theorem cut_facet_iff (h : Form X ℤ) : Facet cut (toCut h) ↔ Facet cor h := by
  have hn : toCut h = 0 ↔ h = 0 := by
    constructor
    · intro hh; apply cor_full; intro S
      have e := cut_dot S h
      rw [hh,dotProduct_zero] at e; omega
    · intro hh; rw [hh,toCut,mulVec_zero]
  have hm : (changeCoords 1 2 : Matrix (Col X) (Col X) ℤ).det ≠ 0 := by
    intro he
    have ht := congrArg Matrix.det (inverse_coords (X := X) 1 2 (by decide))
    rw [det_mul,he,zero_mul,det_smul,det_one,mul_one] at ht
    exact (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)) ht.symm
  have hr (r : Col X → Finset X) :
      (Matrix.of (fun i => cut (r i))).det ≠ 0 ↔ (Matrix.of (fun i => cor (r i))).det ≠ 0 := by
    change (Matrix.of (fun i => cor (r i)) * changeCoords 1 2).det ≠ 0 ↔ _
    rw [det_mul,mul_ne_zero_iff,and_iff_left hm]
  simp only [Facet,ne_eq,hn,cut_dot,mul_eq_zero,show (2 : ℤ) ≠ 0 by decide,false_or,
    mul_nonneg_iff_of_pos_left (show (0 : ℤ) < 2 by decide),hr]

#print axioms cut_edge
#print axioms cut_facet_iff
end CorrelationFacets
