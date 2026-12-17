module
public import FacetRows
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace CorrelationFacets
open Finset Matrix

variable {X : Type} [DecidableEq X] [Fintype X]

def cor (S : Finset X) : Form X ℤ
  | none => 1
  | some e => if e ∈ S.sym2 then 1 else 0

theorem cor_eval (S : Finset X) (h : Form X ℤ) : cor S ⬝ᵥ h = eval h S := by
  simp only [dotProduct,Fintype.sum_option,cor,ite_mul,one_mul,zero_mul,Fintype.sum_ite_mem,eval]

omit [Fintype X] in
theorem cor_binary (S : Finset X) (i : Col X) : cor S i = 0 ∨ cor S i = 1 := by
  cases i <;> simp only [cor] <;> (try split) <;> simp

/-- Rank d for the tight vertices of a full-dimensional d-polytope: a
    nonsingular square augmented matrix with at most one row not tight. -/
def Facet (v : Finset X → Form X ℤ) (h : Form X ℤ) :=
  h ≠ 0 ∧ (∀ S, 0 ≤ v S ⬝ᵥ h) ∧ ∃ (r : Col X → Finset X) (p : Col X),
    (∀ i, i ≠ p → v (r i) ⬝ᵥ h = 0) ∧ (Matrix.of (fun i => v (r i))).det ≠ 0

theorem cor_full (f : Form X ℤ) (hf : ∀ S, cor S ⬝ᵥ f = 0) : f = 0 := by
  simp only [cor_eval] at hf
  have h0 : f none = 0 := by simpa using hf ∅
  have hl (i : X) : coeff f i i = 0 := by simpa [h0] using hf {i}
  funext c; cases c with
  | none => exact h0
  | some e =>
    induction e using Sym2.ind with
    | _ i j =>
      by_cases h : i = j
      · subst j; exact hl i
      have ht := hf {i,j}
      rw [eval_insert _ (by simpa only [mem_singleton] using h),sum_singleton,hf,hl,
        zero_add,zero_add] at ht
      exact ht

variable {V H : Type} [DecidableEq V] [DecidableEq H] {g : Graph V} (P : Helpers g H)
    {k : ℤ} {D : Finset V} {Z : Form (Bit V H) (Test (Bit V H))}

theorem schedule_none (hz : Schedule P k D Z) (i : Col (Bit V H)) :
    Z i = none ↔ i = starCol P := by
  constructor
  · intro h
    cases i with
    | none => rw [hz.1] at h; contradiction
    | some e =>
      induction e using Sym2.ind with
      | _ x y =>
        have ht := hz.2 x y
        rw [show coeff Z x y = none from h] at ht
        rcases x with a|i <;> rcases y with b|j <;> simp only [task] at ht
        · contradiction
        · contradiction
        · contradiction
        · split at ht
          · rename_i he; subst j
            cases i with
            | inl i =>
              simp only [tieTest] at ht; split at ht
              · rename_i hi; subst i; rfl
              · contradiction
            | inr => contradiction
          · split at ht
            · contradiction
            · obtain ⟨_,_,he⟩ := ht; contradiction
  · rintro rfl
    have ht := hz.2 (item (ord P.star)) (item (ord P.star))
    simp only [task,ite_true,tieTest] at ht
    exact ht

variable [Fintype V] [Fintype H]

def table (P : Helpers g H) (Z : Form (Bit V H) (Test (Bit V H))) (vertex : Bool) :
    Matrix (Col (Bit V H)) (Col (Bit V H)) ℤ := Matrix.of fun i =>
  (Z i).elim (if vertex then cor {item (ord P.star)} else Pi.single (starCol P) 1) cor

theorem cast_cor {R : Type} [CommRing R] (S : Finset X) (h : Form X R) :
    (fun i => (cor S i : R)) ⬝ᵥ h = eval h S := by
  simp only [dotProduct,Fintype.sum_option,cor,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
    ite_mul,one_mul,zero_mul,Fintype.sum_ite_mem,eval]

theorem table_unit (hd : Clique g D) (hz : Schedule P k D Z) (vertex : Bool) :
    IsUnit (table P Z vertex).det := by
  let M := table P Z vertex
  have unit (n : ℕ) (hn : 1 < n) : ¬ (n : ℤ) ∣ M.det := by
    let _ : Fact (1 < n) := ⟨hn⟩
    let N := (Int.castRingHom (ZMod n)).mapMatrix M
    have applyN (f : Form (Bit V H) (ZMod n)) (i) :
        (N *ᵥ f) i = (Z i).elim
          (if vertex then eval f {item (ord P.star)} else f (starCol P)) (eval f) := by
      change (fun j => (M i j : ZMod n)) ⬝ᵥ f = _
      simp only [M,table,Matrix.of_apply]
      cases Z i with
      | some S => exact cast_cor S f
      | none =>
        cases vertex
        · simp [dotProduct,Pi.single_apply,apply_ite Int.cast,ite_mul]
        · exact cast_cor _ f
    have hker (f : Form (Bit V H) (ZMod n)) (hf : N *ᵥ f = 0) : f = 0 := by
      have h (i) := congrFun hf i
      simp only [applyN,Pi.zero_apply] at h
      have h0 := h none
      rw [hz.1] at h0
      change eval f ∅ = 0 at h0
      rw [eval_empty] at h0
      apply schedule_kernel P hd hz
      intro i; specialize h i
      revert h
      generalize Z i = t
      cases t <;> cases vertex <;> simp [act,h0,starCol,coeff]
    have hu : IsUnit N := Matrix.mulVec_surjective_iff_isUnit.mp
      (Finite.injective_iff_surjective.mp (by
        intro f f' he
        exact sub_eq_zero.mp (hker _ (by rw [mulVec_sub,he,sub_self]))))
    have hdet := ((Matrix.isUnit_iff_isUnit_det N).mp hu).ne_zero
    intro hdvd; apply hdet
    unfold N
    rw [← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd M.det n).mpr hdvd
  change IsUnit M.det
  rw [Int.isUnit_iff_natAbs_eq]
  have hn : M.det ≠ 0 := by intro he; exact unit 2 (by decide) (he ▸ dvd_zero _)
  have h := Int.natAbs_pos.mpr hn
  by_contra hh
  exact unit M.det.natAbs (by omega) (Int.natAbs_dvd.mpr dvd_rfl)

/-- The row carrying the prescribed coefficient may be dropped. Every
    integral vector perpendicular to the normal has unique integral
    coordinates on the remaining tight rows. Validity is not required. -/
def KernelBasis (k : ℤ) (Z : Form (Bit V H) (Test (Bit V H))) :=
  IsUnit (table P Z false).det ∧
    (∀ i S, Z i = some S → cor S ⬝ᵥ normal P k = 0) ∧
    ∀ u : Form (Bit V H) ℤ, u ⬝ᵥ normal P k = 0 →
      ∃! v : Form (Bit V H) ℤ, v (starCol P) = 0 ∧ v ᵥ* table P Z false = u

theorem integral_basis_of_schedule (hd : Clique g D) (he : (D.card : ℤ) = k)
    (hz : Schedule P k D Z) : KernelBasis P k Z := by
  have hu := table_unit P hd hz false
  have ht (i S) (h : Z i = some S) := (cor_eval S _).trans (schedule_tight P hd he hz i h)
  refine ⟨hu,ht,?_⟩
  intro u h
  let M := table P Z false
  have hm : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hu
  obtain ⟨v,hv⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hm) u
  have hp : M *ᵥ normal P k = Pi.single (starCol P) 1 := by
    funext i
    change M i ⬝ᵥ normal P k = _
    change ((Z i).elim (Pi.single (starCol P) 1) cor) ⬝ᵥ normal P k = _
    rw [Pi.single_apply]
    cases hzi : Z i with
    | none =>
      rw [ite_eq_left ((schedule_none P hz i).mp hzi)]
      change Pi.single (starCol P) (1 : ℤ) ⬝ᵥ normal P k = 1
      rw [single_dotProduct,one_mul]
      exact ite_eq_left rfl
    | some S =>
      rw [ite_eq_right (fun hi => by rw [(schedule_none P hz i).mpr hi] at hzi; contradiction)]
      exact ht i S hzi
  refine ⟨v,⟨?_,hv⟩,fun w hw => Matrix.vecMul_injective_of_isUnit hm (hw.2.trans hv.symm)⟩
  rw [← hv,← dotProduct_mulVec,hp,dotProduct_single,mul_one] at h
  exact h

theorem integral_basis (hd : Clique g D) (he : (D.card : ℤ) = k) :
    ∃ Z, Schedule P k D Z ∧ KernelBasis P k Z := by
  obtain ⟨Z,hz⟩ := schedule_exists P k D
  exact ⟨Z,hz,integral_basis_of_schedule P hd he hz⟩

theorem equality_facet (hu : Upper g k) (hk : 1 ≤ k) (hd : Clique g D) (he : (D.card : ℤ) = k) :
    Facet cor (normal P k) := by
  obtain ⟨Z,hz⟩ := schedule_exists P k D
  refine ⟨?_,fun S => by rw [cor_eval]; exact (valid_iff P hk).mpr hu S,
    fun i => (Z i).getD {item (ord P.star)},starCol P,?_,?_⟩
  · intro h; have ht := congrFun h (starCol P)
    have hstar : normal P k (starCol P) = 1 := ite_eq_left rfl
    rw [hstar,Pi.zero_apply] at ht; contradiction
  · intro i hi
    dsimp only
    cases hzi : Z i with
    | none => exact False.elim (hi ((schedule_none P hz i).mp hzi))
    | some S => exact (cor_eval S _).trans (schedule_tight P hd he hz i hzi)
  · have e : Matrix.of (fun i => cor ((Z i).getD {item (ord P.star)})) = table P Z true := by
      ext i j; simp only [table,Matrix.of_apply]; cases Z i <;> rfl
    rw [e]; exact (table_unit P hd hz true).ne_zero

omit [Fintype V] [Fintype H] in
theorem midpoint (k : ℤ) : normal P (k-1) + normal P (k+1) = normal P k + normal P k := by
  funext i
  cases i with
  | none => rfl
  | some e =>
    induction e using Sym2.ind with
    | _ x y =>
      change entry P (k-1) x y + entry P (k+1) x y = entry P k x y + entry P k x y
      rcases x with a|i|i <;> rcases y with b|j|j <;>
        simp only [entry,wt,charge] <;> (try split_ifs) <;> omega

theorem facet_iff (hk : 2 ≤ k) : Facet cor (normal P k) ↔ Maximum g k := by
  refine ⟨?_,fun ⟨hu,D,hd,he⟩ => equality_facet P hu (by omega) hd he⟩
  rintro ⟨_,valid,r,p,ht,hdet⟩
  have hu := (valid_iff P (show 1 ≤ k by omega)).mp (fun S => by rw [← cor_eval]; exact valid S)
  refine ⟨hu,?_⟩
  by_contra h
  have hlow : Upper g (k-1) := by
    intro S hs
    have hn : (S.card : ℤ) ≠ k := fun he => h ⟨S,hs,he⟩
    have := hu S hs; omega
  let M := Matrix.of (fun i => cor (r i))
  let f := normal P k
  let g' := normal P (k+1)
  have ht' (i) (hi : i ≠ p) : M i ⬝ᵥ g' = 0 := by
    have h1 : 0 ≤ cor (r i) ⬝ᵥ normal P (k-1) := by
      rw [cor_eval]; exact (valid_iff P (by omega)).mpr hlow _
    have h2 : 0 ≤ cor (r i) ⬝ᵥ normal P (k+1) := by
      rw [cor_eval]; exact (valid_iff P (by omega)).mpr (fun S hs => (hu S hs).trans (by omega)) _
    have hh := congrArg (fun v => cor (r i) ⬝ᵥ v) (midpoint P k)
    simp only [dotProduct_add,ht i hi] at hh
    change cor (r i) ⬝ᵥ normal P (k+1) = 0; omega
  let a := M p ⬝ᵥ f
  let b := M p ⬝ᵥ g'
  have inj (u : Form (Bit V H) ℤ) (hh : M *ᵥ u = 0) : u = 0 := by
    have hzero := congrArg (fun v => M.adjugate *ᵥ v) hh
    simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at hzero
    exact (smul_eq_zero.mp hzero).resolve_left hdet
  have hlin : a • g' = b • f := by
    apply sub_eq_zero.mp; apply inj
    rw [mulVec_sub,mulVec_smul,mulVec_smul]
    funext i
    change a * (M i ⬝ᵥ g') - b * (M i ⬝ᵥ f) = 0
    by_cases hi : i = p
    · subst i; exact sub_eq_zero.mpr (mul_comm a b)
    · rw [ht' i hi,show M i ⬝ᵥ f = 0 from ht i hi]; simp
  have hab : a = b := by
    have hp := congrFun hlin (starCol P)
    have hstar (l : ℤ) : normal P l (starCol P) = 1 := ite_eq_left rfl
    simpa only [Pi.smul_apply,f,g',hstar,smul_eq_mul,mul_one] using hp
  have hctrl : a * (k+1) = b * k := congrFun hlin (some s(ctl true,ctl false))
  have ha : a = 0 := by rw [← hab,mul_add,mul_one] at hctrl; omega
  have hf : f = 0 := inj f (by
    funext i; by_cases hi : i = p
    · subst i; exact ha
    · exact ht _ hi)
  have hstar : f (starCol P) = 1 := ite_eq_left rfl
  rw [hf,Pi.zero_apply] at hstar; contradiction

#print axioms integral_basis
#print axioms facet_iff
end CorrelationFacets
