module
public import Uniform
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
namespace Oracle.PH
open Polynomial
noncomputable section

/-- Strong finite form of B-wise independence: every xor mask on any B
positions is implemented by a permutation of the equally weighted seeds.
In particular any two assignments have equinumerous fibers. -/
def Independent (u B bits : ℕ) (G : ℕ → Tape) :=
  ∀ s : Finset ℕ, s.card ≤ B → (∀ q ∈ s, q < 2^u) → ∀ mask : Tape,
    ∃ π : Equiv.Perm (Fin (2^bits)), ∀ i q, q ∈ s →
      G (π i) q = if mask q then !(G i q) else G i q

namespace Seed

variable {F : Type} [Field F] {u : ℕ}

def index (e : F ≃ Fin (2^u)) (i : ℕ) : F := e.symm ⟨i % 2^u,Nat.mod_lt _ (by positivity)⟩

def label (e : F ≃ Fin (2^u)) (x : F) := decide (e x < e (x+1))

theorem flip (e : F ≃ Fin (2^u)) (two : (1:F)+1=0) (x : F) :
    label e (x+1) = !(label e x) := by
  have h : e x ≠ e (x+1) := e.injective.ne (by simp)
  unfold label
  rw [add_assoc,two,add_zero]
  rcases lt_or_gt_of_ne h with h | h <;> simp [h,not_lt_of_ge h.le]

/-- The radix-2^u digits of the seed are the coefficients in increasing
order; no table of polynomial values is used. -/
def radix (e : F ≃ Fin (2^u)) (B : ℕ) : degreeLT F B ≃ Fin (2^(B*u)) :=
  (degreeLTEquiv F B).toEquiv.trans ((Equiv.piCongrRight (fun _ : Fin B => e)).trans
    (finFunctionFinEquiv.trans (finCongr (by rw [← pow_mul,mul_comm]))))

def generator (e : F ≃ Fin (2^u)) (B seed : ℕ) : Tape := fun q =>
  let i : Fin (2^(B*u)) := ⟨seed % 2^(B*u),Nat.mod_lt _ (by positivity)⟩
  label e (eval (index e q) ((radix e B).symm i).val)

theorem gen_fin (e : F ≃ Fin (2^u)) (B : ℕ) (i : Fin (2^(B*u))) (q : ℕ) :
    generator e B i q = label e (eval (index e q) ((radix e B).symm i).val) := by
  simp [generator,Nat.mod_eq_of_lt i.isLt]

theorem independent (e : F ≃ Fin (2^u)) (two : (1:F)+1=0) (B : ℕ) :
    Independent u B (B*u) (generator e B) := by
  intro s hs hr mask
  have inj : Set.InjOn (index e) (↑s : Set ℕ) := by
    intro a ha b hb he
    have he' := congrArg Fin.val (e.symm.injective he)
    simpa [Nat.mod_eq_of_lt (hr a ha),Nat.mod_eq_of_lt (hr b hb)] using he'
  let r := fun i => if mask i then (1:F) else 0
  let d : degreeLT F B := ⟨Lagrange.interpolate s (index e) r, mem_degreeLT.mpr
    ((Lagrange.degree_interpolate_lt r inj).trans_le (Nat.cast_le.mpr hs))⟩
  let π := (radix e B).permCongr (Equiv.addRight d)
  refine ⟨π,fun i q hq => ?_⟩
  have he : (radix e B).symm (π i) = (radix e B).symm i + d := by
    unfold π
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rfl
  rw [gen_fin,gen_fin,he,Submodule.coe_add,eval_add]
  have hd : eval (index e q) d.val = r q := Lagrange.eval_interpolate_at_node r inj hq
  rw [hd]
  cases h : mask q <;> simp [r,h,flip e two]

/-- Binary coefficient order for the bounded search over modulus polynomials. -/
def polyIndex (u : ℕ) : degreeLT (ZMod 2) (u+1) ≃ Fin (2^(u+1)) :=
  (degreeLTEquiv (ZMod 2) (u+1)).toEquiv.trans
    ((Equiv.piCongrRight (fun _ : Fin (u+1) => (ZMod.finEquiv 2).symm.toEquiv)).trans
      finFunctionFinEquiv)

def candidate (u n : ℕ) : (ZMod 2)[X] :=
  ((polyIndex u).symm ⟨n % 2^(u+1),Nat.mod_lt _ (by positivity)⟩).val

def Good (u n : ℕ) := n < 2^(u+1) ∧ (candidate u n).Monic ∧
  (candidate u n).natDegree = u ∧ Irreducible (candidate u n)

theorem has_modulus (u : ℕ) (hu : u ≠ 0) : ∃ n, Good u n := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 u)
  have hi := IsIntegral.of_finite (ZMod 2) x
  have hd := IntermediateField.adjoin.finrank hi
  rw [hx,IntermediateField.finrank_top',GaloisField.finrank 2 hu] at hd
  let p : degreeLT (ZMod 2) (u+1) := ⟨minpoly (ZMod 2) x, mem_degreeLT.mpr (by
    rw [degree_eq_natDegree (minpoly.monic hi).ne_zero,← hd]; exact Nat.cast_lt.mpr (by omega))⟩
  let i := polyIndex u p
  have eq : candidate u i.val = p.val := by
    unfold candidate
    simp only [Nat.mod_eq_of_lt i.isLt,Fin.eta]
    exact congrArg Subtype.val ((polyIndex u).symm_apply_apply p)
  exact ⟨i.val,i.isLt,eq.symm ▸ (show p.val.Monic from minpoly.monic hi),
    by rw [eq]; exact hd.symm,by rw [eq]; exact minpoly.irreducible hi⟩

/-- Least binary encoding, not an arbitrary choice of an isomorphism or field. -/
def first (u : ℕ) (hu : u ≠ 0) : ℕ := by
  classical
  exact Nat.find (has_modulus u hu)

theorem first_spec (u : ℕ) (hu : u ≠ 0) : Good u (first u hu) := by
  classical
  exact Nat.find_spec (has_modulus u hu)

def packing {p : (ZMod 2)[X]} (hm : p.Monic) (hd : p.natDegree = u) :
    AdjoinRoot p ≃ Fin (2^u) :=
  (AdjoinRoot.powerBasis' hm).basis.equivFun.toEquiv.trans
    ((Equiv.piCongrRight (fun _ => (ZMod.finEquiv 2).symm.toEquiv)).trans
      (finFunctionFinEquiv.trans (finCongr (by rw [AdjoinRoot.powerBasis'_dim,hd]))))

def source : Source := fun j =>
  let u := tally (j+1)
  have hu : u ≠ 0 := by unfold u tally; positivity
  let p := candidate u (first u hu)
  have h := first_spec u hu
  letI : Fact (Irreducible p) := ⟨h.2.2.2⟩
  generator (packing h.2.1 h.2.2.1) (2^tally j)

theorem source_independent (j : ℕ) :
    Independent (tally (j+1)) (2^tally j) (seedBits j) (source j) := by
  let u := tally (j+1)
  have hu : u ≠ 0 := by unfold u tally; positivity
  let p := candidate u (first u hu)
  have h := first_spec u hu
  let inst : Fact (Irreducible p) := ⟨h.2.2.2⟩
  have two : (1 : AdjoinRoot p) + 1 = 0 := by
    simpa only [map_add,map_one,map_zero] using
      congrArg (algebraMap (ZMod 2) (AdjoinRoot p)) (CharTwo.add_self_eq_zero (1 : ZMod 2))
  exact independent (packing h.2.1 h.2.2.1) two (2^tally j)

#print axioms source_independent
end Seed
end
end Oracle.PH
