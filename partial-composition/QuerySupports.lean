module

public import QueryCrowding
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {X A J : Type} [Fintype X] [Fintype A] [Fintype J]

def failures (p : X → J → Finset A) (b : ℕ) := univ.biUnion fun x => many (p x) b

lemma failures_bound {b q : ℕ} {p : X → J → Finset A}
    (small : ∀ x, ∃ u, (∀ j, (p x j).card ≤ u) ∧ q*u ≤ Fintype.card A) (hb : b ≤ Fintype.card J) :
    q^b * (failures p b).card ≤
      Fintype.card X * (Fintype.card J).choose b * Fintype.card (J → A) := by
  unfold failures
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum,mul_assoc,← card_univ,← Nat.nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  obtain ⟨u,bound,le⟩ := small x
  exact rare bound le hb

lemma avoid {p : X → J → Finset A} {b : ℕ} {f : J → A} (h : f ∉ failures p b) (x : X) :
    #{j | f j ∈ p x j} < b :=
  lt_of_not_ge fun e => h (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩)

private lemma good_list {b q : ℕ} {p : X → J → Finset A} (a : A)
    (small : ∀ x, ∃ u, (∀ j, (p x j).card ≤ u) ∧ q*u ≤ Fintype.card A)
    (hb : b ≤ Fintype.card J) (num : Fintype.card X * (Fintype.card J).choose b < q^b) :
    ∃ e : J → A, ∀ x, #{j | e j ∈ p x j} < b := by
  have h := failures_bound small hb
  have pos : 0 < Fintype.card (J → A) := Fintype.card_pos_iff.mpr ⟨fun _ => a⟩
  have lt : (failures p b).card < (univ : Finset (J → A)).card := by
    rw [card_univ]
    by_contra! no
    exact (Nat.mul_lt_mul_of_pos_right num pos).not_ge ((Nat.mul_le_mul_left _ no).trans h)
  obtain ⟨e,_,ne⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨e,avoid ne⟩

/-- All choices are finite. The single selected list works simultaneously
    for every test set u, prior to selecting target labels. -/
theorem supports {n k t M L b : ℕ} (hk : 2*k ≤ n) (ht : t ≤ k) (ratio : k ≤ 16*t)
    (hL : 2^64*L ≤ n) (hb : b ≤ M) (budget : L^2*b ≤ M)
    (saving : 2^n * M^b < ((2^32)^t)^b) :
    ∃ e : Fin M → (Fin k ↪ Fin n), ∀ u : Finset (Fin n), u.card ≤ L →
      L^2 * #{j | t ≤ (u ∩ support (e j)).card} ≤ M := by
  let p (u : Finset (Fin n)) (_j : Fin M) := if u.card ≤ L then crowded k t u else ∅
  let A := Fin k ↪ Fin n
  have small (u : Finset (Fin n)) : ∃ v, (∀ j, (p u j).card ≤ v) ∧
      (2^32)^t*v ≤ Fintype.card A := by
    by_cases h : u.card ≤ L
    · exact ⟨(crowded k t u).card,fun _ => by simp [p,h],
        crowding hk ht ratio u ((Nat.mul_le_mul_left _ h).trans hL)⟩
    · exact ⟨0,fun _ => by simp [p,h],by simp⟩
  have num : Fintype.card (Finset (Fin n)) * (Fintype.card (Fin M)).choose b < ((2^32)^t)^b := by
    rw [Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)).trans_lt saving
  let a : A := Fin.castLEEmb (show k ≤ n by omega)
  obtain ⟨e,hit⟩ := good_list a small (by rwa [Fintype.card_fin]) num
  refine ⟨e,fun u hu => ?_⟩
  have count := hit u
  refine (Nat.mul_le_mul_left _ ((card_le_card ?_).trans count.le)).trans budget
  intro j hj
  have bad : e j ∈ p u j := by
    simp only [p,ite_eq_left hu]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  let : DecidableEq (Fin k ↪ Fin n) := fun x y => Classical.propDecidable (x = y)
  exact mem_filter.mpr ⟨mem_univ _,bad⟩

end PartialComposition.Quantum.Samples
