module
public import WeightedWitness
public import WeightedBands
public import WeightedFarSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical
variable {N : ℕ} {v : Fin N → ℝ} {B : ℝ}

namespace Shell
abbrev Index (N : ℕ) := Fin 5 × Fin (N+1)

def inBand (z : Index N) (s : Bool) (x : Cube (Fin N)) :=
  bandSide z.1 s (2^z.2.val) (sites x).card

/-- Slots with no opposite partner must not charge even the occupied side. -/
def active (A C : Set (Cube (Fin N))) (z : Index N) :=
  ∃ x ∈ A, ∃ y ∈ C, inBand z false x ∧ inBand z true y

def bill (v : Fin N → ℝ) (B : ℝ) (z : Index N) : ℝ :=
  if z.1.val < 3 then 48*B else 48*(gauge v (2^z.2.val) / (↑(2^z.2.val : ℕ) : ℝ))

private theorem bill_nonneg (pos : ∀ i, 0 ≤ v i) (hb : 0 ≤ B) (z : Index N) : 0 ≤ bill v B z := by
  have nn : 0 ≤ gauge v (2^z.2.val) := add_nonneg (sum_nonneg fun i _ => pos i) (Real.sqrt_nonneg _)
  unfold bill; split <;> positivity

private theorem total (pos : ∀ i, 0 ≤ v i) (cap : ∀ i, v i ≤ B) (hb : 0 ≤ B)
    (side : Bool) (x : Cube (Fin N)) (S : Set (Index N))
    (mem : ∀ z ∈ S, inBand z side x)
    (bound : ∀ z ∈ S, gauge v (2^z.2.val) ≤ 4*B*(↑(2^z.2.val : ℕ) : ℝ)) :
    ∑ z ∈ univ.filter (fun z => z ∈ S), bill v B z ≤ 30720*B := by
  rw [sum_filter, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _j : Fin 5, 6144*B := by
      refine sum_le_sum fun j _ => ?_
      let K := univ.filter (fun k : Fin (N+1) => (j,k) ∈ S)
      rw [← sum_filter]
      by_cases hj : j.val < 3
      · have size : K.card ≤ 2 := by
          refine (card_le_card ?_).trans (near_card N j side (sites x).card hj)
          intro k hk
          exact mem_filter.mpr ⟨mem_univ _, mem (j,k) (mem_filter.mp hk).2⟩
        change ∑ k ∈ K, bill v B (j,k) ≤ _
        simp only [bill, hj, ite_true, sum_const, nsmul_eq_mul]
        have hs : (K.card : ℝ) ≤ 2 := by exact_mod_cast size
        nlinarith
      · have far := far_sum pos (B:=4*B) (fun i => by linarith [cap i]) (by positivity) K
          (fun k hk => bound (j,k) (mem_filter.mp hk).2)
        change ∑ k ∈ K, bill v B (j,k) ≤ _
        simp only [bill, hj, ite_false, ← mul_sum]
        linarith
    _ = 30720*B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

private theorem slot (pos : ∀ i, 0 ≤ v i) (hb : 0 ≤ B) (z : Index N)
    (L T : Set (Cube (Fin N)))
    (lo : ∀ x ∈ L, inBand z false x) (hi : ∀ y ∈ T, inBand z true y)
    (price : ∀ x ∈ L, ∀ y ∈ T, (sites x).card ≠ (sites y).card ∧
      gauge v (2^z.2.val) ≤ (Nat.dist (sites x).card (sites y).card : ℝ) * (2*B)) :
    HasWitness v L T (bill v B z) := by
  have nn := bill_nonneg pos hb z
  rw [show bill v B z = 24 * (bill v B z / 24) by ring]
  refine HasWitness.rectangle pos (by positivity) (2^z.2.val)
    (fun x hx => band_small (lo x hx)) (fun y hy => band_small (hi y hy)) ?_
  intro x hx y hy
  obtain ⟨ne, cost⟩ := price x hx y hy
  refine ⟨ne, ?_⟩
  unfold bill; split
  · convert cost using 2; ring
  · rename_i hj
    have le := (band_pair (lo x hx) (hi y hy)).2.2 (by omega)
    have le' : (↑(2^z.2.val : ℕ) : ℝ) ≤ 2 * (Nat.dist (sites x).card (sites y).card : ℝ) := by
      exact_mod_cast le
    have den : 0 < (↑(2^z.2.val : ℕ) : ℝ) := by positivity
    have g : 0 ≤ gauge v (2^z.2.val) := add_nonneg (sum_nonneg fun i _ => pos i) (Real.sqrt_nonneg _)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right le' g]

/-- The same five shapes work on the reflected upper half. -/
theorem half (pos : ∀ i, 0 ≤ v i) (order : Antitone v) (cap : ∀ i, v i ≤ B) (hb : 0 ≤ B)
    (A C : Set (Cube (Fin N)))
    (ha : ∀ x ∈ A, 2*(sites x).card ≤ N) (hc : ∀ y ∈ C, 2*(sites y).card ≤ N)
    (price : ∀ x ∈ A, ∀ y ∈ C, (sites x).card ≠ (sites y).card ∧
      gauge v (max (sites x).card (sites y).card) ≤ (Nat.dist (sites x).card (sites y).card : ℝ)*B) :
    HasWitness v A C (30720*B) := by
  let L (z : Index N) := {x | x ∈ A ∧ inBand z false x ∧ active A C z}
  let T (z : Index N) := {y | y ∈ C ∧ inBand z true y ∧ active A C z}
  have localCost (z : Index N) (x) (hx : x ∈ A) (y) (hy : y ∈ C)
      (u : inBand z false x) (t : inBand z true y) :
      gauge v (2^z.2.val) ≤ (Nat.dist (sites x).card (sites y).card : ℝ)*(2*B) := by
    have step := gauge_le_two_mul pos order (band_pair u t).1
    linarith [(price x hx y hy).2]
  have base (z : Index N) (hz : active A C z) :
      gauge v (2^z.2.val) ≤ 4*B*(↑(2^z.2.val : ℕ) : ℝ) := by
    obtain ⟨x,hx,y,hy,u,t⟩ := hz
    have d : (Nat.dist (sites x).card (sites y).card : ℝ) ≤ 2*(↑(2^z.2.val : ℕ) : ℝ) := by
      have top := (band_pair u t).2.1
      exact_mod_cast (show Nat.dist (sites x).card (sites y).card ≤ 2*2^z.2.val by unfold Nat.dist; omega)
    exact (localCost z x hx y hy u t).trans ((mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ 2*B)).trans_eq (by ring))
  refine HasWitness.glue L T (bill v B) ?_ ?_ ?_ ?_
  · intro z
    exact slot pos hb z (L z) (T z) (fun _ h => h.2.1) (fun _ h => h.2.1)
      (fun x hx y hy => ⟨(price x hx.1 y hy.1).1, localCost z x hx.1 y hy.1 hx.2.1 hy.2.1⟩)
  · intro x hx y hy
    have ax := ha x hx
    have cy := hc y hy
    obtain ⟨z,⟨u,t⟩,uniq⟩ := band_cover (N:=N) (by omega) (by omega) (price x hx y hy).1
    have live : active A C z := ⟨x,hx,y,hy,u,t⟩
    exact ⟨z,⟨⟨hx,u,live⟩,⟨hy,t,live⟩⟩,fun k hk => uniq k ⟨hk.1.2.1,hk.2.2.1⟩⟩
  · exact fun x _ => total pos cap hb false x {z | x ∈ L z} (fun _ h => h.2.1) (fun z h => base z h.2.2)
  · exact fun y _ => total pos cap hb true y {z | y ∈ T z} (fun _ h => h.2.1) (fun z h => base z h.2.2)

#check half
#print axioms half
end Shell
end PartialComposition.Weighted
