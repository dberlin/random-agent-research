module

public import QuerySamples
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {n k t : ℕ}

def support (e : Fin k ↪ Fin n) := univ.map e

lemma positions (e : Fin k ↪ Fin n) (u : Finset (Fin n)) :
    (u ∩ support e).card = #{i | e i ∈ u} := by
  have a : u ∩ support e = (univ.filter fun i => e i ∈ u).map e := by
    ext x
    constructor
    · intro h
      obtain ⟨b,c⟩ := mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := mem_map.mp c
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  rw [a,card_map]

def crowded (k t : ℕ) (u : Finset (Fin n)) :=
  univ.filter fun e : Fin k ↪ Fin n => t ≤ (u ∩ support e).card

private lemma forget (k t : ℕ) (u : Finset (Fin n)) :
    (crowded k t u).card ≤ (many (fun _ : Fin k => u) t).card := by
  refine card_le_card_of_injOn (fun e => e.toFun) ?_ ?_
  · intro e he
    have hit := (mem_filter.mp he).2
    rw [positions] at hit
    let : DecidableEq (Fin k) := fun a b => Classical.propDecidable (a = b)
    refine mem_filter.mpr ⟨mem_univ _,hit.trans (card_le_card ?_)⟩
    intro j hj
    have use : e j ∈ u := (mem_filter.mp hj).2
    let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
    exact mem_filter.mpr ⟨mem_univ _,use⟩
  · exact fun _ _ _ _ eq => Function.Embedding.ext (congrFun eq)

private lemma population (hk : 2*k ≤ n) :
    n^k ≤ 2^k * Fintype.card (Fin k ↪ Fin n) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

/-- A coarse absolute constant in the horizon allows us to charge even
    the full `2^k` difference between unrestricted and injective samples. -/
theorem crowding (hk : 2*k ≤ n) (ht : t ≤ k) (ratio : k ≤ 16*t)
    (u : Finset (Fin n)) (small : 2^64 * u.card ≤ n) :
    (2^32)^t * (crowded k t u).card ≤ Fintype.card (Fin k ↪ Fin n) := by
  have count := rare (p:=fun _ : Fin k => u) (u:=u.card) (q:=2^64) (b:=t) (fun _ => le_rfl)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  have h : (2^64)^t * (many (fun _ : Fin k => u) t).card ≤ k.choose t * n^k := by
    let : DecidableEq (Fin k) := fun a b => Classical.propDecidable (a = b)
    simpa only [Fintype.card_fun,Fintype.card_fin] using count
  have g := (Nat.mul_le_mul_left _ (forget k t u)).trans h
  have bound : 2^k*2^k ≤ (2^32)^t := by
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((2:ℕ)^32)^t by positivity)
  rw [← mul_assoc,← mul_pow,← pow_add]
  refine g.trans ((Nat.mul_le_mul (Nat.choose_le_two_pow k t) (population hk)).trans ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ bound

end PartialComposition.Quantum.Samples
