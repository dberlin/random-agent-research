module
public import ParityFields

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {m : ℕ} {ι : Type}

private def aggregate (f : ι → Mask m) (A : Finset ι) : Mask m where
  val x := ∏ i ∈ A, (f i).val x
  zero := by simp [Mask.zero]
  add := by intros; simp only [Mask.add, prod_mul_distrib]
  trunc := by intro x; simp only [Mask.trunc]

private theorem agree (a b : Mask m)
    (h : ∀ j : Fin m, a.val (2^j.val) = b.val (2^j.val)) (x : ℕ) : a.val x = b.val x := by
  have low (n : ℕ) (hn : n ≤ m) (y : ℕ) (hy : y < 2^n) : a.val y = b.val y := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero] at hy
      rw [show y = 0 by omega, a.zero, b.zero]
    | succ n ih =>
      by_cases small : y < 2^n
      · exact ih (by omega) y small
      rw [pow_succ] at hy
      have div : y / 2^n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have bound : y ^^^ 2^n < 2^n := by
        apply (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).mp
        rw [Nat.xor_div_two_pow, div, Nat.div_self (Nat.two_pow_pos n), Nat.xor_self]
      have eq := ih (by omega) _ bound
      rw [a.add, b.add, h ⟨n, hn⟩] at eq
      exact mul_right_cancel₀ (by intro hz; have := b.sq (2^n); simp [hz] at this) eq
  rw [← a.trunc x, ← b.trunc x]
  exact low m le_rfl _ (Nat.mod_lt _ (Nat.two_pow_pos m))

/-- A parity bit and the signs on singleton addresses suffice to identify a subproduct.
A collision lets us replace the union by the intersection, dropping an even number. -/
theorem shorten (S : Finset ι) (f : ι → Mask m) :
    ∃ T ⊆ S, T.card ≤ m+1 ∧ T.card % 2 = S.card % 2 ∧
      ∀ x, ∏ i ∈ T, (f i).val x = ∏ i ∈ S, (f i).val x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ m+1
    · exact ⟨S, Subset.rfl, small, rfl, fun _ => rfl⟩
    let code (A : Finset ι) : Fin 2 × (Fin m → Bool) :=
      (⟨A.card % 2, Nat.mod_lt _ (by decide)⟩, fun j => decide ((aggregate f A).val (2^j.val) = 1))
    have size : (univ : Finset (Fin 2 × (Fin m → Bool))).card < S.powerset.card := by
      simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, card_powerset, mul_comm 2, ← pow_succ]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    obtain ⟨A, ha, B, hb, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
      (f := code) (fun _ _ => mem_univ _)
    have par : A.card % 2 = B.card % 2 := congrArg (fun c => c.1.val) eq
    have same : ∀ x, (aggregate f A).val x = (aggregate f B).val x := by
      apply agree
      intro j
      have e := congrArg (fun c => c.2 j) eq
      simp only [code, decide_eq_decide] at e
      have sign (g : Mask m) : g.val (2^j.val) = 1 ∨ g.val (2^j.val) = -1 :=
        sq_eq_one_iff.mp (by rw [pow_two, g.sq])
      rcases sign (aggregate f A) with u | u
      · exact u.trans (e.mp u).symm
      rcases sign (aggregate f B) with v | v
      · exact (e.mpr v).trans v.symm
      · exact u.trans v.symm
    have sub : A ∪ B ⊆ S := union_subset (mem_powerset.mp ha) (mem_powerset.mp hb)
    have inc : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
    let D := (A ∪ B) \ (A ∩ B)
    have ds : D ⊆ S := sdiff_subset.trans sub
    have dn : D.Nonempty := by
      apply sdiff_nonempty.mpr
      intro bad
      exact ne (Subset.antisymm (subset_union_left.trans (bad.trans inter_subset_right))
        (subset_union_right.trans (bad.trans inter_subset_left)))
    have even : D.card % 2 = 0 := by
      have := card_union_add_card_inter A B
      have dc := card_sdiff_of_subset inc
      unfold D
      omega
    obtain ⟨T, ht, bound, parity, prod⟩ := ih _ (sdiff_ssubset ds dn)
    refine ⟨T, ht.trans sdiff_subset, bound, ?_, fun x => ?_⟩
    · have := card_sdiff_add_card_eq_card ds
      omega
    · have one : (aggregate f (A ∪ B)).val x * (aggregate f (A ∩ B)).val x = 1 := by
        calc
          _ = (aggregate f A).val x * (aggregate f B).val x := prod_union_inter
          _ = 1 := by rw [same, Mask.sq]
      have drop : ∏ i ∈ D, (f i).val x = 1 := by
        have split : (∏ i ∈ D, (f i).val x) * (aggregate f (A ∩ B)).val x =
            (aggregate f (A ∪ B)).val x := prod_sdiff inc
        rwa [← split, mul_assoc, Mask.sq, mul_one] at one
      rw [prod, ← prod_sdiff ds, drop, mul_one]

#check shorten
#print axioms shorten
end
end PartialComposition.Secret.Linear.ParityPrice
