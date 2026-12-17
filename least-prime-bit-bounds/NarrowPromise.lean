module
public import NarrowSize

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset GrowingBudget SieveModel
open scoped Classical
variable {m d b : ℕ} {x : Input m} {a : Bool} {X : Finset ℕ}

lemma Y_sub (m d : ℕ) (X : Finset ℕ) : Y m d X ⊆ D m d 1 X := by
  intro x hx
  obtain ⟨p,hp,q,hq,hq',he⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,p,hp,{q},by simp,by simpa using And.intro hq hq',by simpa [periodOf] using he⟩

/-- Both sides of the promise use the actual least prime of the input, not a
certificate supplied to the program. Its binary length is exactly `d`. -/
def Certified (d b : ℕ) (x : Input m) (a : Bool) :=
  let N := number x
  Squarefree N ∧ indicated x = a ∧ 2^(d-1) < N.minFac ∧ N.minFac < 2^d ∧
  (∀ q, Nat.Prime q → q ∣ N → q ≤ 2^d → q = N.minFac) ∧ N.primeFactors.card ≤ 1+b

theorem D_certified (hx : x ∈ D m d b (classSet d a)) : Certified d b x a := by
  obtain ⟨p,hp,V,hcard,hV,he⟩ := (mem_filter.mp hx).2
  obtain ⟨pp,hlo,hhi⟩ := classes_dyadic _ _ p hp
  have hn : p ∉ V := fun h => hhi.not_gt (hV _ h).2
  let U := insert p V
  have hu (q) (h : q ∈ U) : Nat.Prime q := (mem_insert.mp h).elim (fun e => e.symm ▸ pp) (fun h => (hV _ h).1)
  have e : number x = periodOf U := by rw [he];unfold U periodOf;rw [prod_insert hn]
  have hs : Squarefree (number x) := by
    rw [e]
    apply squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hu _ hi) (hu _ hj)).mpr hij)
    · exact fun p h => (hu p h).prime.squarefree
  have hf : (number x).primeFactors = U := by rw [e];exact Nat.primeFactors_prod hu
  have only (q) (h : Nat.Prime q) (hd : q ∣ number x) (hl : q ≤ 2^d) : q = p := by
    have hq := Nat.mem_primeFactors.mpr ⟨h,hd,hs.ne_zero⟩
    rw [hf] at hq
    exact (mem_insert.mp hq).resolve_right (fun h => hl.not_gt (hV q h).2)
  have hp' : p ∣ number x := by rw [he];exact dvd_mul_right ..
  have hmin := only _ (Nat.minFac_prime (number_range x).1.ne') (Nat.minFac_dvd _) ((Nat.minFac_le_of_dvd pp.one_lt hp').trans hhi.le)
  have bit : indicated x = a := indicated_of_residue x a (by rw [hmin];exact (mem_filter.mp hp).2.2)
  unfold Certified;dsimp only;rw [hmin,hf]
  refine ⟨hs,bit,hlo,hhi,only,?_⟩
  unfold U;rw [card_insert_of_notMem hn];omega

theorem Y_certified (hx : x ∈ Y m d (classSet d a)) : Certified d 1 x a ∧ (number x).primeFactors.card = 2 := by
  obtain ⟨p,hp,q,hq,hq',he⟩ := (mem_filter.mp hx).2
  have h := classes_dyadic _ _ p hp
  exact ⟨D_certified (Y_sub _ _ _ hx),(Nat.squarefree_and_primeFactors_card_eq_two_iff _).mpr
    ⟨p,q,h.2.2.trans hq',h.1,hq,he.symm⟩ |>.2⟩

#print axioms Y_certified
#print axioms D_certified
end LeastPrimeBitBounds.Narrow
