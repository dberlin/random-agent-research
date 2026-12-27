import Mathlib
import Composition

/-!
# Corollary 17: from minimal simple groups to all finite groups

A *minimal simple group* is a nonabelian finite simple group all of whose proper subgroups are
solvable.  This file proves the passage used after Proposition 16 of the paper:

* a nonabelian finite simple group `S` has a subgroup `K` that is minimal among the non-solvable
  subgroups; `K` is perfect, and for a maximal proper normal subgroup `N` of `K` the kernel `N`
  is solvable and `K ⧸ N` is a minimal simple group (`exists_minimalSimple_section`);
* hence, if every minimal simple group has the bound, then every nonabelian finite simple group
  has it, by Theorem 13(d) and (c) (`hard_simple_of_minimalSimple`), and so does every finite
  group, by Theorem 15 (`hard_of_minimalSimple`).

`corollary17_of_labelClasses` concludes Corollary 17 from the statement `MinimalSimpleLabelClasses`
that every minimal simple group has a label class.  `Corollary17.lean` proves that statement from
Thompson's classification and the Hasse bound, using Proposition 16 as formalized in `PSL2.lean`,
`SmallGroups.lean` and `Suzuki.lean`.
-/

namespace DepthThree

open Subgroup
open scoped commutatorElement

/-- A nonabelian finite simple group all of whose proper subgroups are solvable. -/
def MinimalSimple (T : Type) [Group T] : Prop :=
  Finite T ∧ IsSimpleGroup T ∧ (∃ a b : T, a * b ≠ b * a) ∧
    ∀ H : Subgroup T, H ≠ ⊤ → Group.IsSolvable H

/-- `G` has a label class in the sense of Section 6 (in the form used by `hard_of_goodClass`). -/
def HasLabelClass (G : Type) [Group G] : Prop :=
  ∃ C : Set G, GoodClass G C ∧ SplitTwo G C

theorem HasLabelClass.hard {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) {G : Type} [Group G]
    (h : HasLabelClass G) : Hard m d G := by
  obtain ⟨C, hC, hS⟩ := h
  exact hard_of_goodClass hm hd hC hS

theorem hasLabelClass_A5 : HasLabelClass (alternatingGroup (Fin 5)) :=
  ⟨_, goodClass_A5, splitTwo_A5⟩

/-- A subgroup of a subgroup is solvable if its image in the ambient group is. -/
theorem isSolvable_of_map_subtype {S : Type} [Group S] (K : Subgroup S) (L : Subgroup K)
    (h : Group.IsSolvable (L.map K.subtype)) : Group.IsSolvable L :=
  have := h
  Group.isSolvable_of_isSolvable_injective
    (f := (L.equivMapOfInjective K.subtype K.subtype_injective).toMonoidHom)
    (L.equivMapOfInjective K.subtype K.subtype_injective).injective

/-- In a group all of whose proper subgroups are solvable, every proper subgroup of a subgroup
`K` whose proper subgroups (in the ambient group) are solvable is solvable. -/
theorem isSolvable_of_ne_top {S : Type} [Group S] [Finite S] (K : Subgroup S)
    (hmin : ∀ L : Subgroup S, L < K → Group.IsSolvable L) (L : Subgroup K) (hL : L ≠ ⊤) :
    Group.IsSolvable L := by
  refine isSolvable_of_map_subtype K L (hmin _ ?_)
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro heq
    apply hL
    rw [eq_top_iff]
    intro x _
    have hx : (x : S) ∈ L.map K.subtype := by rw [heq]; exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := Subtype.ext hyx
    rwa [← this]

/-- **The minimal simple section.** A finite group that is not solvable has a subgroup `K`
that is perfect and a normal subgroup `N` of `K` that is solvable with `K ⧸ N` minimal simple. -/
theorem exists_minimalSimple_section {S : Type} [Group S] [Finite S] (hS : ¬ Group.IsSolvable S) :
    ∃ (K : Subgroup S) (N : Subgroup K) (_ : N.Normal),
      ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⊤ ∧ Group.IsSolvable N ∧ MinimalSimple (K ⧸ N) := by
  classical
  -- a subgroup of least order among the non-solvable ones
  have hne : ({K : Subgroup S | ¬ Group.IsSolvable K} : Set (Subgroup S)).Nonempty := by
    refine ⟨⊤, fun h => hS ?_⟩
    have := h
    exact Group.isSolvable_of_isSolvable_injective (f := (Subgroup.topEquiv (G := S)).symm.toMonoidHom)
      (Subgroup.topEquiv (G := S)).symm.injective
  obtain ⟨K, hK, hmin'⟩ :=
    (measure (fun K : Subgroup S => Nat.card K)).wf.has_min _ hne
  have hK : ¬ Group.IsSolvable K := hK
  have hmin : ∀ L : Subgroup S, L < K → Group.IsSolvable L := by
    intro L hL
    by_contra hns
    exact hmin' L hns (Subgroup.card_lt_of_lt hL)
  have hsub : ∀ L : Subgroup K, L ≠ ⊤ → Group.IsSolvable L := isSolvable_of_ne_top K hmin
  -- `K` is perfect
  have hperf : ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⊤ := by
    by_contra hne
    have h1 : Group.IsSolvable (commutator K) := hsub _ hne
    have := h1
    apply hK
    exact Group.isSolvable_of_ker_le_range (commutator K).subtype (Group.Abelianization.of (G := K))
      (by rw [Group.Abelianization.ker_of, Subgroup.range_subtype])
  -- a maximal proper normal subgroup
  have hnt : Nontrivial K := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hK (Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _))
  obtain ⟨N, hNn, hNt, hmax⟩ := exists_maximal_normal (B := K)
  have hsimp : IsSimpleGroup (K ⧸ N) := isSimpleGroup_quotient_of_maximal N hNt hmax
  have hNs : Group.IsSolvable N := hsub N hNt
  refine ⟨K, N, hNn, hperf, hNs, inferInstance, hsimp, ?_, ?_⟩
  · -- the quotient is not abelian
    by_contra hcomm
    push Not at hcomm
    have : Group.IsSolvable (K ⧸ N) := Group.isSolvable_of_comm hcomm
    have := hNs
    apply hK
    exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  · -- proper subgroups of the quotient are solvable
    intro H hH
    have hsurj := QuotientGroup.mk'_surjective N
    have hcomap : H.comap (QuotientGroup.mk' N) ≠ ⊤ := by
      intro htop
      apply hH
      rw [← Subgroup.map_comap_eq_self_of_surjective hsurj H, htop, ← MonoidHom.range_eq_map,
        MonoidHom.range_eq_top.2 hsurj]
    have h1 : Group.IsSolvable (H.comap (QuotientGroup.mk' N)) := hsub _ hcomap
    have := h1
    exact Group.isSolvable_of_surjective
      (f := (QuotientGroup.mk' N).subgroupComap H)
      ((QuotientGroup.mk' N).subgroupComap_surjective H hsurj)

/-- **From minimal simple groups to simple groups.** If every minimal simple group has the
bound, then so does every nonabelian finite simple group (Theorem 13(d) for the solvable kernel
of the minimal simple section, then Theorem 13(c)). -/
theorem hard_simple_of_minimalSimple {m d : ℕ}
    (h : ∀ (T : Type) [Group T], MinimalSimple T → Hard m d T)
    (S : Type) [Group S] [Finite S] (hsimp : IsSimpleGroup S) (hna : ∃ a b : S, a * b ≠ b * a) :
    Hard m d S := by
  have hS : ¬ Group.IsSolvable S := by
    intro hsol
    obtain ⟨a, b, hab⟩ := hna
    exact hab (IsSimpleGroup.comm_iff_isSolvable.2 hsol a b)
  obtain ⟨K, N, hNn, hperf, hNs, hT⟩ := exists_minimalSimple_section hS
  have hQ : Hard m d (K ⧸ N) := h _ hT
  have hker : Group.IsSolvable (QuotientGroup.mk' N).ker := by
    rw [QuotientGroup.ker_mk']
    exact hNs
  have := hker
  have hKhard : Hard m d K :=
    Hard.of_solvable_kernel (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hQ
  refine hKhard.of_normalClosure hperf K.subtype (fun R _ _ => ?_)
  have hncl : (Subgroup.normalClosure (K.subtype.range : Set S)).Normal :=
    Subgroup.normalClosure_normal
  rcases hncl.eq_bot_or_eq_top with hbot | htop
  · -- then `K` is trivial, so it is perfect and abelian at once
    exfalso
    have hKle : K ≤ (⊥ : Subgroup S) := by
      rw [← hbot]
      refine le_trans ?_ Subgroup.le_normalClosure
      rw [Subgroup.range_subtype]
    obtain ⟨a, b, hab⟩ := hT.2.2.1
    obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective N b
    apply hab
    have ha : a' = 1 := Subtype.ext (Subgroup.mem_bot.1 (hKle a'.2))
    have hb : b' = 1 := Subtype.ext (Subgroup.mem_bot.1 (hKle b'.2))
    rw [ha, hb]
  · rw [htop]
    exact le_top

/-- If every minimal simple group has the bound, then every finite group has it. -/
theorem hard_of_minimalSimple {m d : ℕ}
    (h : ∀ (T : Type) [Group T], MinimalSimple T → Hard m d T)
    (G : Type) [Group G] [Finite G] : Hard m d G :=
  hard_of_forall_simple (fun S _ _ hs hna => hard_simple_of_minimalSimple h S hs hna)

/-- Every minimal simple group has a label class.  Proved in `Corollary17.lean`
(`minimalSimpleLabelClasses`) from Thompson's classification and the Hasse bound. -/
def MinimalSimpleLabelClasses : Prop :=
  ∀ (T : Type) [Group T], MinimalSimple T → HasLabelClass T

/-- Corollary 17 from label classes for the minimal simple groups.  The unconditional form
(relative to cited literature only) is `corollary17` in `Corollary17.lean`. -/
theorem corollary17_of_labelClasses (hyp : MinimalSimpleLabelClasses) {m d : ℕ} (hm : 2 ≤ m)
    (hd : 1 ≤ d) (G : Type) [Group G] [Finite G] : Hard m d G :=
  hard_of_minimalSimple (fun T _ hT => (hyp T hT).hard hm hd) G

/-- The label class of a group passes to isomorphic groups at the level of the bound. -/
theorem HasLabelClass.hard_of_mulEquiv {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) {G T : Type}
    [Group G] [Group T] (h : HasLabelClass G) (e : T ≃* G) : Hard m d T :=
  (h.hard hm hd).of_mulEquiv e.symm

/-- The hypothesis of `MinimalSimple` is satisfiable only by non-solvable groups, and the
section theorem is not vacuous: `A₅` is not solvable, so it has a minimal simple section. -/
theorem exists_minimalSimple_section_A5 :
    ∃ (K : Subgroup (alternatingGroup (Fin 5))) (N : Subgroup K) (_ : N.Normal),
      ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⊤ ∧ Group.IsSolvable N ∧ MinimalSimple (K ⧸ N) := by
  refine exists_minimalSimple_section (fun hsol => Equiv.Perm.not_isSolvable_fin_5 ?_)
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 5)).subtype Equiv.Perm.sign
    (by rw [Subgroup.range_subtype]; exact le_rfl)

end DepthThree

#print axioms DepthThree.exists_minimalSimple_section
#print axioms DepthThree.hard_simple_of_minimalSimple
#print axioms DepthThree.hard_of_minimalSimple
#print axioms DepthThree.corollary17_of_labelClasses
#print axioms DepthThree.exists_minimalSimple_section_A5
