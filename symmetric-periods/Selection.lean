module

public import Runs
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace SymmetricPeriods.Run
open Finset

variable {I A : Type} [Fintype I] [Fintype A] {H : A → Type} [∀ a, Fintype (H a)]
    {Q t : ℕ}

/-- One shared choice per coordinate. Only the number of constraints on
    each site matters; different sites may have arbitrarily overlapping scopes. -/
theorem select [∀ a, Nonempty (H a)] (pos : 0 < Q) (small : ∀ a, Fintype.card (H a) ≤ Q)
    (s : I → Finset A) (light : ∀ i, (s i).card ≤ t) (want : ∀ _ : I, ∀ a, H a) :
    ∃ (z : ∀ a, H a) (S : Finset I), Fintype.card I ≤ Q^t * S.card ∧
      ∀ i ∈ S, ∀ a ∈ s i, z a = want i a := by
  classical
  let options (i : I) (a : A) : Finset (H a) := if a ∈ s i then {want i a} else univ
  let good := fun i => Fintype.piFinset (options i)
  let keep := fun z => univ.filter fun i => z ∈ good i
  have price (i : I) : Fintype.card (∀ a, H a) ≤ Q^t * (good i).card := by
    unfold good
    rw [Fintype.card_pi, Fintype.card_piFinset]
    calc
      _ ≤ ∏ a, (if a ∈ s i then Q else 1) * (options i a).card := by
        apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro a _
        by_cases h : a ∈ s i
        · simpa [options, h] using small a
        · simp [options, h]
      _ = Q^(s i).card * ∏ a, (options i a).card := by
        rw [prod_mul_distrib, Fintype.prod_ite_mem, prod_const]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (light i))
  have count : (∑ i, (good i).card) = ∑ z, (keep z).card := by
    calc
      _ = ∑ i, ∑ z, if z ∈ good i then 1 else 0 :=
        sum_congr rfl fun i _ => card_eq_sum_ite (subset_univ _)
      _ = _ := by rw [sum_comm]; simp [keep]
  have found : ∃ z, Fintype.card I ≤ Q^t * (keep z).card := by
    by_contra! bad
    have lo := sum_le_sum (s := univ) (fun i _ => price i)
    have hi := sum_lt_sum_of_nonempty univ_nonempty (fun z _ => bad z)
    rw [← mul_sum, count] at lo
    rw [← mul_sum] at hi
    simp only [sum_const, card_univ, smul_eq_mul] at lo hi
    exact (Nat.lt_irrefl _) ((lo.trans_lt hi).trans_eq (Nat.mul_comm _ _))
  obtain ⟨z, hz⟩ := found
  refine ⟨z, keep z, hz, ?_⟩
  intro i hi a ha
  have mem := Fintype.mem_piFinset.mp (mem_filter.mp hi).2 a
  simpa [options, ha] using mem

omit [Fintype I] in
private theorem single {G : Type} [Group G] (l : List (I × G))
    (once : (l.map Prod.fst).Nodup) (i : I) : ∃ z, accepts l z i := by
  induction l with
  | nil => exact ⟨1, by simp [accepts]⟩
  | cons v l ih =>
    obtain ⟨j, x⟩ := v
    rw [List.map_cons, List.nodup_cons] at once
    by_cases eq : i = j
    · subst j
      refine ⟨x, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with h | h
      · exact Or.inr (congrArg Prod.snd h)
      · exact (once.1 (List.mem_map.mpr ⟨(i,y), h, rfl⟩)).elim
    · obtain ⟨z, hz⟩ := ih once.2
      exact ⟨z, fun y hy => hz y ((List.mem_cons.mp hy).resolve_left
        (fun h => eq (congrArg Prod.fst h)))⟩

/-- Full price for ordered runs. No prescribed increments, aligned subset,
    or lower bound on individual run lengths is assumed. -/
theorem sparse_size [DecidableEq I] [∀ a, Group (H a)] {p q : ℕ}
    (hp : 0 < p) (pos : 0 < q) (cop : Nat.Coprime q p)
    (f : ZMod p → Bool) (live : ∃ x y, f x ≠ f y) (e : Equiv.Perm (ZMod p))
    (run : ∀ a, List (Slot I (H a))) (once : ∀ a, ((changes (run a)).map Prod.fst).Nodup)
    (orders : ∀ a (x : H a), x ^ q = 1) (big : 0 < Q) (small : ∀ a, Fintype.card (H a) ≤ Q)
    (s : I → Finset A) (light : ∀ i, (s i).card ≤ t)
    (covers : ∀ a i x, (i,x) ∈ changes (run a) → x ≠ 1 → a ∈ s i)
    (g : (∀ a, H a) → Bool)
    (decode : ∀ B : Finset I, f (e ↑B.card) = g (fun a => value B (run a))) :
    Fintype.card I < Q^t * (q*(q*Fintype.card A+1)+(p-1)) := by
  classical
  choose want hw using fun (i : I) (a : A) => single _ (once a) i
  obtain ⟨z, S, num, matchAll⟩ := select big small s light want
  let j : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have ok (a : A) (i : S) : accepts (changes (run a)) (z a) (j i) := by
    intro x hx
    by_cases one : x = 1
    · exact Or.inl one
    rw [matchAll i i.property a (covers a i x hx one)]
    exact hw i a x hx
  have bound := size hp pos cop f live e run z (fun a => orders a _) j ok g
    (fun B => by simpa only [card_map] using decode (B.map j))
  rw [Fintype.card_coe] at bound
  exact num.trans_lt (Nat.mul_lt_mul_of_pos_left bound (pow_pos big _))

end SymmetricPeriods.Run
