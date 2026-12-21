import Mathlib
import Groups

/-!
# Theorem 15: the bound from the nonabelian composition factors

`Hard.of_compositionFactors`: a finite group `G` has the bound if every nonabelian simple
quotient `B ⧸ K` of a subnormal subgroup `B` of `G` has it. By the Jordan–Hölder theorem these
quotients are exactly the composition factors of `G` (every composition factor is one of them,
and a simple quotient of a subnormal subgroup can be refined into a composition series), so this
is Theorem 15 of the paper. Abelian simple quotients need no hypothesis: they are solvable.

The induction runs over a maximal proper normal subgroup `N` of a subnormal subgroup `B`: the
quotient `B ⧸ N` is simple, `N` is subnormal in `G` and smaller, and `Hard.of_extension` combines
the two.
-/

namespace DepthThree

open Subgroup

/-- A normal subgroup of a finite group that is maximal among the proper normal subgroups. -/
theorem exists_maximal_normal {B : Type} [Group B] [Finite B] [Nontrivial B] :
    ∃ N : Subgroup B, N.Normal ∧ N ≠ ⊤ ∧
      ∀ N' : Subgroup B, N'.Normal → N' ≠ ⊤ → N ≤ N' → N' = N := by
  have hwf : WellFounded (fun a b : Subgroup B => b < a) := by
    refine Subrelation.wf (r := InvImage (· < ·) (fun N : Subgroup B => Nat.card B - Nat.card N))
      ?_ (InvImage.wf _ wellFounded_lt)
    intro a b hab
    show Nat.card B - Nat.card a < Nat.card B - Nat.card b
    have h1 : Nat.card b < Nat.card a := Subgroup.card_lt_of_lt hab
    have h2 : Nat.card a ≤ Nat.card B := Subgroup.card_le_card_group a
    omega
  have hne : ({N : Subgroup B | N.Normal ∧ N ≠ ⊤} : Set (Subgroup B)).Nonempty :=
    ⟨⊥, Subgroup.normal_bot, bot_ne_top⟩
  obtain ⟨N, ⟨hNn, hNt⟩, hmin⟩ := hwf.has_min _ hne
  refine ⟨N, hNn, hNt, fun N' hN'n hN't hle => ?_⟩
  by_contra hne'
  exact hmin N' ⟨hN'n, hN't⟩ (lt_of_le_of_ne hle (Ne.symm hne'))

/-- The quotient by a maximal proper normal subgroup is simple. -/
theorem isSimpleGroup_quotient_of_maximal {B : Type} [Group B] (N : Subgroup B) [N.Normal]
    (hNt : N ≠ ⊤) (hmax : ∀ N' : Subgroup B, N'.Normal → N' ≠ ⊤ → N ≤ N' → N' = N) :
    IsSimpleGroup (B ⧸ N) := by
  have : Nontrivial (B ⧸ N) := QuotientGroup.nontrivial_iff.2 hNt
  refine ⟨fun M hM => ?_⟩
  have hsurj := QuotientGroup.mk'_surjective N
  have hle : N ≤ M.comap (QuotientGroup.mk' N) := by
    intro x hx
    show QuotientGroup.mk' N x ∈ M
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact M.one_mem
  by_cases htop : M.comap (QuotientGroup.mk' N) = ⊤
  · right
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj M, htop, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 hsurj]
  · left
    have heq := hmax _ (hM.comap _) htop hle
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj M, heq, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']

/-- **Theorem 15.** A finite group has the bound if every nonabelian simple quotient of every
subnormal subgroup has it; these quotients are the nonabelian composition factors. -/
theorem Hard.of_compositionFactors {m d : ℕ} {G : Type} [Group G] [Finite G]
    (h : ∀ B : Subgroup G, B.IsSubnormal → ∀ (K : Subgroup B) [K.Normal],
      IsSimpleGroup (B ⧸ K) → (∃ a b : B ⧸ K, a * b ≠ b * a) → Hard m d (B ⧸ K)) :
    Hard m d G := by
  have key : ∀ k : ℕ, ∀ B : Subgroup G, Nat.card B = k → B.IsSubnormal → Hard m d B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro B hBk hB
      by_cases hnt : Nontrivial B
      · obtain ⟨N, hNn, hNt, hmax⟩ := exists_maximal_normal (B := B)
        have := hNn
        have hsimp := isSimpleGroup_quotient_of_maximal N hNt hmax
        have hQ : Hard m d (B ⧸ N) := by
          by_cases hcomm : ∀ a b : B ⧸ N, a * b = b * a
          · have := Group.isSolvable_of_comm hcomm
            exact hard_of_isSolvable
          · push Not at hcomm
            exact h B hB N hsimp hcomm
        -- `N` as a subgroup of `G`
        let N' : Subgroup G := N.map B.subtype
        have hN'B : N' ≤ B := by
          rintro _ ⟨x, -, rfl⟩
          exact x.2
        have hsub : N'.subgroupOf B = N := by
          show (N.map B.subtype).comap B.subtype = N
          exact Subgroup.comap_map_eq_self_of_injective B.subtype_injective N
        have hN'sn : N'.IsSubnormal :=
          Subgroup.IsSubnormal.step N' B hN'B hB (by rw [hsub]; exact hNn)
        have hcardN : Nat.card N' = Nat.card N :=
          (Nat.card_congr (N.equivMapOfInjective B.subtype B.subtype_injective).toEquiv).symm
        have hlt : Nat.card N < Nat.card B := by
          have := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.2 hNt)
          rwa [Subgroup.card_top] at this
        have hN' : Hard m d N' := ih _ (hBk ▸ hcardN ▸ hlt) N' rfl hN'sn
        have hN : Hard m d N :=
          hN'.of_mulEquiv (N.equivMapOfInjective B.subtype B.subtype_injective).symm
        exact Hard.of_extension N hN hQ
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have := hnt
        have : Group.IsSolvable B := Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _)
        exact hard_of_isSolvable
  exact (key _ ⊤ rfl Subgroup.IsSubnormal.top).of_mulEquiv Subgroup.topEquiv

/-- If every nonabelian finite simple group has the bound, then every finite group has it
(the form in which Theorem 15 gives Corollary 17). -/
theorem hard_of_forall_simple {m d : ℕ}
    (h : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
      Hard m d S)
    {G : Type} [Group G] [Finite G] : Hard m d G :=
  Hard.of_compositionFactors (fun _ _ _ _ hs hna => h _ hs hna)

end DepthThree

#print axioms DepthThree.exists_maximal_normal
#print axioms DepthThree.isSimpleGroup_quotient_of_maximal
#print axioms DepthThree.Hard.of_compositionFactors
#print axioms DepthThree.hard_of_forall_simple
