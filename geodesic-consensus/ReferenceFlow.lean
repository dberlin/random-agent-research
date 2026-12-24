module

public import MarkedSites
public import BinaryMatching
public import PathTransport
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S : Word I}

/-- A template turn, with the two marks in opposite original classes. -/
structure Switch (S : Word I) extends Turn S where
  i : I
  j : I
  hi : Y i = b
  hj : Y j = b
  opp : S i ≠ S j

namespace Switch

def fee (t : Switch S) (σ τ : Perm I) : ℝ := jump (t.mark t.i σ) (t.mark t.j τ)

def Compatible (t : Switch S) (s : Word I) (σ τ : Perm I) : Prop :=
  S ∘ σ = s ∧ S ∘ τ = s ∧ t.Y ∘ σ = t.Y ∘ τ

def block (t : Switch S) (s y : Word I) :=
  Binary.matrix (joint S t.Y s y) (t.mark t.i) (t.mark t.j)

def edge (t : Switch S) (s : Word I) (σ τ : Perm I) :=
  (∑ y, t.block s y σ τ) / (atVertex S s).card

private lemma project (t : Switch S) (s : Word I) (σ : Perm I) :
    (∑ y, Binary.flag (joint S t.Y s y) σ) / (atVertex S s).card = given S s σ := by
  by_cases h : S ∘ σ = s <;> simp [Binary.flag,joint,h,given,one_div]

private lemma support (t : Switch S) (s : Word I) (σ τ : Perm I) (live : 0 < t.edge s σ τ) :
    t.Compatible s σ τ := by
  have pos : 0 < ∑ y, t.block s y σ τ := by
    by_contra! bad
    exact live.not_ge (div_nonpos_of_nonpos_of_nonneg bad (Nat.cast_nonneg _))
  obtain ⟨y,hy⟩ : ∃ y, 0 < t.block s y σ τ := by
    by_contra! bad
    exact pos.not_ge (sum_nonpos fun y _ => bad y)
  have a := Binary.matching (joint S t.Y s y) (t.mark t.i) (t.mark t.j)
  have left : 0 < Binary.flag (joint S t.Y s y) σ := by
    rw [← a.2.1]
    exact hy.trans_le (single_le_sum (fun x _ => a.1 σ x) (mem_univ τ))
  have right : 0 < Binary.flag (joint S t.Y s y) τ := by
    rw [← a.2.2.1]
    exact hy.trans_le (single_le_sum (fun x _ => a.1 x τ) (mem_univ σ))
  have mem (x : Perm I) (h : 0 < Binary.flag (joint S t.Y s y) x) : x ∈ joint S t.Y s y := by
    by_contra no
    simp [Binary.flag,no] at h
  obtain ⟨_,l,a₁⟩ := mem_filter.mp (mem _ left)
  obtain ⟨_,r,a₂⟩ := mem_filter.mp (mem _ right)
  exact ⟨l,r,a₁.trans a₂.symm⟩

/-- Recouple inside each joint fibre. The state is the entire relabelling,
    so the chosen next site can still be read on the next edge. -/
theorem coupling (t : Switch S) (s : Word I) :
    (∀ σ τ, 0 ≤ t.edge s σ τ) ∧
    (∀ σ, ∑ τ, t.edge s σ τ = given S s σ) ∧
    (∀ τ, ∑ σ, t.edge s σ τ = given S s τ) ∧
    (∀ σ τ, 0 < t.edge s σ τ → t.Compatible s σ τ) ∧
    (∑ σ, ∑ τ, t.edge s σ τ * t.fee σ τ) = t.charge s := by
  have a (y) := Binary.matching (joint S t.Y s y) (t.mark t.i) (t.mark t.j)
  refine ⟨fun σ τ => div_nonneg (sum_nonneg fun y _ => (a y).1 σ τ) (Nat.cast_nonneg _),
    ?_,?_,t.support s,?_⟩
  · intro σ
    unfold edge; rw [← sum_div,sum_comm,← t.project]
    exact congrArg (· / ((atVertex S s).card : ℝ)) (sum_congr rfl fun y _ => (a y).2.1 σ)
  · intro τ
    unfold edge; rw [← sum_div,sum_comm,← t.project]
    exact congrArg (· / ((atVertex S s).card : ℝ)) (sum_congr rfl fun y _ => (a y).2.2.1 τ)
  · simp only [edge,div_mul_eq_mul_div,sum_mul,← sum_div,Turn.charge,conditional_eq]
    congr 1
    conv_lhs => arg 2; ext σ; rw [sum_comm]
    rw [sum_comm,← sum_fiberwise (atVertex S s) (fun σ : Perm I => t.Y ∘ σ) t.price]
    refine sum_congr rfl fun y _ => ?_
    have eq : (atVertex S s).filter (fun σ : Perm I => t.Y ∘ σ = y) = joint S t.Y s y := by
      ext; simp [atVertex,joint]
    rw [eq]
    exact (a y).2.2.2.trans (t.imbalance s y t.i t.j t.hi t.hj t.opp)

variable {n : ℕ}

/-- A deterministic bound on compatible relabellings suffices. Only the
    shared word at each turn and the fixed start need to be retained. -/
theorem bill (t : Fin n → Switch S) {s : Word I} (hs : s ∈ layer I (ones S)) (D : ℝ)
    (bound : ∀ p : ℕ → Perm I, S ∘ p 0 = s →
      (∀ k : Fin n, (t k).Compatible s (p k.val) (p (k.val+1))) →
      D ≤ ∑ k : Fin n, (t k).fee (p k.val) (p (k.val+1))) :
    D ≤ ∑ k, (t k).charge s := by
  let w := fun k : ℕ => if h : k < n then (t ⟨k,h⟩).edge s else fun _ _ => 0
  let c := fun k : ℕ => if h : k < n then (t ⟨k,h⟩).fee else fun _ _ => 0
  have flow : Transport.Flow n (fun _ => given S s) w := by
    refine ⟨?_,?_,?_,?_⟩
    · intro σ; unfold given; split <;> positivity
    · intro k hk; simpa only [w,dite_eq_left hk] using ((t ⟨k,hk⟩).coupling s).1
    · intro k hk; simpa only [w,dite_eq_left hk] using ((t ⟨k,hk⟩).coupling s).2.1
    · intro k hk; simpa only [w,dite_eq_left hk] using ((t ⟨k,hk⟩).coupling s).2.2.1
  have unit : ∑ σ, given S s σ = 1 := by
    obtain ⟨σ,eq⟩ := permuted_word (mem_layer.mp hs).symm
    rw [← eq]; exact given_mass S σ
  have b := flow.bill unit c (fun _ => 0) D (by
    intro p live
    have start : S ∘ p 0 = s := by
      by_contra no
      have pos := live.1
      simp [given,no] at pos
    have ok (k : Fin n) : (t k).Compatible s (p k.val) (p (k.val+1)) := by
      apply (t k).support
      simpa only [w,dite_eq_left k.isLt] using live.2 k.val k.isLt
    rw [zero_add,Finset.sum_range]
    simpa only [c,dite_eq_left (Fin.isLt _)] using bound p start ok)
  simp only [mul_zero,sum_const_zero,zero_add,Finset.sum_range] at b
  refine b.trans_eq (sum_congr rfl fun k _ => ?_)
  simpa only [w,c,dite_eq_left k.isLt] using ((t k).coupling s).2.2.2.2

/-- The conditional charge hypothesis has been discharged by an actual flow. -/
theorem moment (t : Fin n → Switch S) (D : Word I → ℝ)
    (nonneg : ∀ s ∈ layer I (ones S), 0 ≤ D s)
    (bound : ∀ s ∈ layer I (ones S), ∀ p : ℕ → Perm I, S ∘ p 0 = s →
      (∀ k : Fin n, (t k).Compatible s (p k.val) (p (k.val+1))) →
      D s ≤ ∑ k : Fin n, (t k).fee (p k.val) (p (k.val+1))) :
    layerMean (ones S) (fun s => Real.exp (D s ^ 2 / (4 * (∑ k, (t k).scale⁻¹)^2))) ≤ 2 :=
  exp_bill (fun k => (t k).toTurn) D fun s hs => ⟨nonneg s hs,bill t hs _ (bound s hs)⟩

end Switch
end
end GeodesicConsensus.Reference
