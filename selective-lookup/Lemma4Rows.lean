module

public import Lemma4Thin
public import ExposureGood

/-! A deterministic second stage of the adaptive restriction. Its choice
is a function of the leaf alone, not of any unrevealed variable. -/

@[expose] public section
namespace SelectiveLookup.Thin
open Finset
open Real (log)
open scoped Classical
noncomputable section
variable {b B : ℕ}

def light (π : PA b B) (r : ℕ) := univ.filter fun i => π.rowCount i ≤ r

def Good (π : PA b B) (r k : ℕ) (R : Finset (Fin B)) : Prop :=
  R ⊆ light π r ∧ R.card = k ∧ ∀ a : Word b, ∑ i ∈ R, Zrow r π i a ≤ 64 * k

def rows (r k : ℕ) (π : PA b B) : Finset (Fin B) :=
  if h : ∃ R, Good π r k R then h.choose else ∅

theorem rows_good (S : Strategy b B) (X : Addr b B) {r k t : ℕ}
    (ht : 2 * t ≤ (r + 1) * B) (hk : 4 * k ≤ B)
    (hsize : (2 : ℝ)^r * log ((2 : ℝ)^b) ≤ 12 * k)
    (hcount : (S.leaf X).count < t)
    (hload : ∀ a : Word b, ∑ i, Zrow r (S.leaf X) i a ≤ 2 * B) :
    Good (S.leaf X) r k (rows r k (S.leaf X)) := by
  have hh : 2 * (heavyRows S r X).card ≤ B := by
    have hu := card_heavyRows_mul_le S r X
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r + 1 by omega)
    rw [mul_assoc, mul_comm B]
    omega
  have hcard : (light (S.leaf X) r).card + (heavyRows S r X).card = B := by
    unfold light heavyRows
    simp only [← not_le]
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have h : ∃ R, Good (S.leaf X) r k R :=
    exact_rows (light (S.leaf X) r) (Zrow r (S.leaf X)) (by positivity : (0 : ℝ) < 2 ^ r)
      (Zrow_nonneg r (S.leaf X)) (Zrow_le r (S.leaf X)) hload (by omega) k hk
      (by simpa [Word] using hsize)
  rw [rows, dite_eq_left h]
  exact h.choose_spec

def free (S : Strategy b B) (r k : ℕ) (X : Addr b B) :=
  freeBits (S.leaf X) (rows r k (S.leaf X))

theorem leaf_same (S : Strategy b B) (r k : ℕ) {X Y : Addr b B}
    (h : SameOff (free S r k X) X Y) : S.leaf Y = S.leaf X := by
  apply S.run_eq_of_agrees (B * b)
  intro i j v hv
  have hn : (i,j) ∉ free S r k X := by
    intro hm
    exact Option.some_ne_none v (hv.symm.trans (mem_filter.mp hm).2.2)
  rw [h i j hn]
  exact S.agrees_run X (B * b) i j v hv

theorem consistent (S : Strategy b B) (r k : ℕ) : FreeConsistent (free S r k) := by
  intro X Y h
  unfold free
  rw [leaf_same S r k h]

theorem distribution (S : Strategy b B) (X : Addr b B) {r k : ℕ} (hr : r < b)
    (h : Good (S.leaf X) r k (rows r k (S.leaf X))) :
    (freeRows (free S r k X)).card = k ∧
    ∀ a : Word b, ∑ i ∈ freeRows (free S r k X), rowLaw (free S r k X) X i a ≤
      64 * k / 2 ^ b := by
  let R := rows r k (S.leaf X)
  let ω : Sel 1 B := fun i _ => decide (i ∉ R)
  have hsel : selRows ω = R := by ext i; simp [selRows,ω]
  have hg : goodRows S r ω X = R := by
    rw [goodRows,hsel]
    exact filter_true_of_mem fun i hi => (mem_filter.mp (h.1 hi)).2
  have he : free S r k X = freeOf S r ω X := by rw [freeOf,hg]; rfl
  rw [he,freeRows_freeOf S hr ω X]
  refine ⟨by rw [hg]; exact h.2.1,?_⟩
  intro a
  rw [sum_congr rfl (fun i hi => rowLaw_freeOf S r ω X hi a), ← sum_div,hg]
  exact div_le_div_of_nonneg_right (h.2.2 a) (by positivity)

end
end SelectiveLookup.Thin
