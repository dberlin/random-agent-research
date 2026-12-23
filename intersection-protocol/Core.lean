import Packing
import Tree

/-! Theorem 8: a public core on equal layers. -/
namespace IntersectionProtocol
open Finset
namespace Core
variable {α : Type*} [DecidableEq α]

/-- The two layer constraints are on the sum, with multiplicities. -/
def allowed (k g : ℕ) (A : Finset α) (l : List (Finset α)) : Prop :=
  (l.map (fun S => (S \ A).card)).sum ≤ min (k - A.card) (g + A.card)

noncomputable def order (P : Finset (Finset α)) (col : Finset α → Bool) (k g : ℕ) :=
  packingWith P col (allowed k g) + 1

def keep (Q : Finset (Finset α)) (A : Finset α) := Q.filter (A ⊆ ·)

/-- Choose a maximal core with more than one third of the pool remaining.
If it keeps over two thirds, then no point outside it can be frequent. -/
theorem select (Q : Finset (Finset α)) (T : Finset α) (hq : Q.Nonempty)
    (ht : ∀ S ∈ Q, T ⊆ S) : ∃ A, T ⊆ A ∧ Q.card < 3*(keep Q A).card ∧
      (2*Q.card < 3*(keep Q A).card → ∀ e ∉ A, 3*(Q.filter (e ∈ ·)).card ≤ 2*Q.card) := by
  let pools := (Q.biUnion id).powerset.filter (fun A => Q.card < 3*(keep Q A).card ∧ T ⊆ A)
  have ht' : keep Q T = Q := filter_true_of_mem ht
  have hn : pools.Nonempty := by
    have := card_pos.mpr hq
    obtain ⟨S, hs⟩ := hq
    exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (fun e he => mem_biUnion.mpr ⟨S, hs, ht S hs he⟩),
      by rw [ht']; omega, subset_rfl⟩⟩
  obtain ⟨A, ha, maximal⟩ := exists_max_image pools Finset.card hn
  obtain ⟨hs, hsize, htA⟩ := mem_filter.mp ha
  refine ⟨A, htA, hsize, ?_⟩
  intro hlarge e he
  by_contra! hfreq
  have eq : keep Q (insert e A) = keep Q A ∩ Q.filter (e ∈ ·) := by
    ext S
    simp only [keep, mem_filter, insert_subset_iff, mem_inter]
    tauto
  have hu := card_le_card (show keep Q A ∪ Q.filter (e ∈ ·) ⊆ Q from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have hc := card_union_add_card_inter (keep Q A) (Q.filter (e ∈ ·))
  obtain ⟨S, hS⟩ := card_pos.mp (show 0 < (Q.filter (e ∈ ·)).card by omega)
  have hgood : insert e A ∈ pools := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨?_, mem_powerset.mp hs⟩),
      by rw [eq]; omega, htA.trans (subset_insert _ _)⟩
    exact mem_biUnion.mpr ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
  have := maximal _ hgood
  rw [card_insert_of_notMem he] at this
  omega

/-- Disjoint petals inside a private input use at most its residual capacity. -/
theorem volume (x A : Finset α) (l : List (Finset α)) (sub : ∀ S ∈ l, S ⊆ x)
    (pw : l.Pairwise (fun S R => Disjoint (S \ A) (R \ A))) :
    (l.map (fun S => (S \ A).card)).sum ≤ (x \ A).card := by
  induction l generalizing x with
  | nil => simp
  | cons S l ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp pw
    have hsub : S \ A ⊆ x \ A := sdiff_subset_sdiff (sub _ List.mem_cons_self) subset_rfl
    have tail := ih (x \ (S \ A)) (by
      intro R hr e he
      refine mem_sdiff.mpr ⟨sub _ (List.mem_cons_of_mem S hr) he, fun h => ?_⟩
      exact disjoint_left.mp (hd R hr) h (mem_sdiff.mpr ⟨he, (mem_sdiff.mp h).2⟩)) hp
    rw [sdiff_right_comm] at tail
    have := card_sdiff_add_card_eq_card hsub
    simp only [List.map_cons, List.sum_cons]
    omega

theorem no_full (P Q : Finset (Finset α)) (col : Finset α → Bool) (k g : ℕ)
    (A T x : Finset α) (l : List (Finset α)) (hx : x.card = k) (hta : T ⊆ A)
    (sub : Q ⊆ P) (small : ∀ S ∈ Q, 2*order P col k g*(S \ T).card ≤ g+T.card)
    (mem : ∀ S ∈ l, S ∈ keep Q A ∧ S ⊆ x)
    (pw : l.Pairwise (fun S R => Disjoint (S \ A) (R \ A)))
    (hc : l.map col = List.replicate (order P col k g) false ++ List.replicate (order P col k g) true) :
    False := by
  let q := order P col k g
  have len : l.length = 2*q := by
    have h := congrArg List.length hc
    simpa [q, two_mul] using h
  have hq : 0 < q := Nat.succ_pos _
  have ha : A ⊆ x := by
    obtain ⟨S, hs⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
    exact (mem_filter.mp (mem _ hs).1).2.trans (mem _ hs).2
  have h : IsWitness P col A q l := by
    refine ⟨fun S hs => ?_, hc, pw⟩
    obtain ⟨hS, hA⟩ := mem_filter.mp (mem S hs).1
    exact ⟨sub hS, hA⟩
  have charge (r : List (Finset α)) (hr : ∀ S ∈ r, S ∈ Q) :
      2*q*(r.map (fun S => (S \ A).card)).sum ≤ r.length * (g+T.card) := by
    induction r with
    | nil => simp
    | cons S r ih =>
      have hS : 2*q*(S \ A).card ≤ g+T.card := (Nat.mul_le_mul_left _
        (card_le_card (sdiff_subset_sdiff (Subset.refl S) hta))).trans (small _ (hr _ List.mem_cons_self))
      rw [List.map_cons, List.sum_cons, List.length_cons, mul_add, Nat.succ_mul r.length]
      have := ih fun R hR => hr R (List.mem_cons_of_mem _ hR)
      omega
  have bound : allowed k g A l := by
    apply le_min
    · have hv := volume x A l (fun _ h => (mem _ h).2) pw
      rwa [card_sdiff_of_subset ha, hx] at hv
    · have ht := charge l (fun _ h => (mem_filter.mp (mem _ h).1).1)
      rw [len] at ht
      exact (Nat.le_of_mul_le_mul_left ht (by omega)).trans (Nat.add_le_add_left (card_le_card hta) _)
  exact Nat.not_succ_le_self _ (packingWith_max (allowed k g) h bound)

end Core
end IntersectionProtocol
