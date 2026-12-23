import Core
import Deterministic

/-! Full-layer analogue of Lemma 11: the two packing inequalities give
enough capacity both inside an input and outside the entire witness. -/
namespace IntersectionProtocol.Core
open Finset
variable {α : Type*} [DecidableEq α]

theorem attained (P : Finset (Finset α)) (col : Finset α → Bool) (k g : ℕ) :
    ∃ A l, IsWitness P col A (order P col k g - 1) l ∧ allowed k g A l := by
  classical
  have h : IsWitness P col ∅ 0 [] := by simp [IsWitness]
  exact Nat.findGreatest_spec (P := fun b => ∃ A l, IsWitness P col A b l ∧ allowed k g A l)
    h.bound ⟨∅, [], h, by simp [allowed]⟩

/-- The full support costs the core once and the petals with multiplicities. -/
theorem support (A : Finset α) (l : List (Finset α)) :
    (A ∪ l.toFinset.biUnion id).card ≤ A.card + (l.map (fun S => (S \ A).card)).sum := by
  induction l with
  | nil => simp
  | cons S l ih =>
    have hs : A ∪ (S::l).toFinset.biUnion id ⊆ (A ∪ l.toFinset.biUnion id) ∪ (S \ A) := by
      intro e he
      simp only [List.toFinset_cons, biUnion_insert, id_eq, mem_union, mem_sdiff] at he ⊢
      tauto
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [List.map_cons, List.sum_cons]
    omega

variable [Fintype α]

omit [Fintype α] in
theorem fill (G W : Finset α) (k : ℕ) (dis : Disjoint G W)
    (X : Finset α) (sub : X ⊆ G) (lo : k ≤ X.card + W.card) (hi : X.card ≤ k) :
    ∃ Y : Finset α, Y.card = k ∧ X ⊆ Y ∧ Y ⊆ X ∪ W := by
  obtain ⟨R, hr, card⟩ := exists_subset_card_eq (show k-X.card ≤ W.card by omega)
  refine ⟨X ∪ R, ?_, subset_union_left, union_subset_union subset_rfl hr⟩
  rw [card_union_of_disjoint (dis.mono sub hr), card]
  omega

/-- Distinct private maps are needed because the padding pools are disjoint.
The side conditions hold for *all* bit strings, not only for promised pairs. -/
theorem embedding (P : Finset (Finset α)) (col : Finset α → Bool) (k g : ℕ)
    (hg : Fintype.card α = 2*k+g) :
    let b := order P col k g - 1
    ∃ X Y : Finset (Bool × Fin b) → Finset α,
      (∀ u, (X u).card = k) ∧ (∀ v, (Y v).card = k) ∧
      ∀ u v i, u ∩ v = {i} → X u ∩ Y v ∈ P ∧ col (X u ∩ Y v) = i.1 := by
  intro b
  by_cases hb0 : b = 0
  · obtain ⟨S, _, hs⟩ := exists_subset_card_eq (show k ≤ (univ : Finset α).card by
      rw [card_univ, hg]; omega)
    exact ⟨fun _ => S, fun _ => S, fun _ => hs, fun _ => hs,
      fun _ _ i _ => absurd i.2.isLt (by omega)⟩
  obtain ⟨A, l, hw, cap⟩ := attained P col k g
  have hk : A.card ≤ k := by
    by_contra! hn
    have hsum : (l.map (fun S => (S \ A).card)).sum = 0 := by
      have := (le_min_iff.mp cap).1
      omega
    have zero : ∀ S ∈ l, S = A := by
      intro S hs
      have hv : (S \ A).card ≤ (l.map (fun S => (S \ A).card)).sum :=
        List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem hs)
      have eq : S \ A = ∅ := card_eq_zero.mp (by omega)
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp eq) (hw.1 _ hs).2
    have hb : b = 0 := by
      by_contra! hp
      let i : Fin b := ⟨0, Nat.pos_of_ne_zero hp⟩
      have both : IsWitness l.toFinset col A b l :=
        ⟨fun S hs => ⟨List.mem_toFinset.mpr hs, (hw.1 S hs).2⟩, hw.2⟩
      obtain ⟨a', ha', _⟩ := both.array
      have h₀ := (ha' (false,i)).2.2
      have h₁ := (ha' (true,i)).2.2
      rw [zero _ (List.mem_toFinset.mp (ha' (false,i)).1)] at h₀
      rw [zero _ (List.mem_toFinset.mp (ha' (true,i)).1)] at h₁
      exact Bool.false_ne_true (h₀.symm.trans h₁)
    exact hb0 hb
  let G := A ∪ l.toFinset.biUnion id
  have sup := support A l
  obtain ⟨ck, cg⟩ := le_min_iff.mp cap
  have size : G.card ≤ k := by unfold G; omega
  have outside : 2*(k-A.card) ≤ Gᶜ.card := by rw [card_compl, hg]; unfold G; omega
  obtain ⟨W, hwg, hW⟩ := exists_subset_card_eq (show k-A.card ≤ Gᶜ.card by omega)
  let V := Gᶜ \ W
  have hV : k-A.card ≤ V.card := by unfold V; rw [card_sdiff_of_subset hwg]; omega
  have both : IsWitness l.toFinset col A b l :=
    ⟨fun S hs => ⟨List.mem_toFinset.mpr hs, (hw.1 S hs).2⟩, hw.2⟩
  obtain ⟨f, hf⟩ := both.embed
  let H := fun u => A ∪ (f u ∩ G)
  have sub (u) : H u ⊆ G := union_subset subset_union_left inter_subset_right
  have has (u) : A.card ≤ (H u).card := card_le_card subset_union_left
  choose X hX using fun u => fill G W k (disjoint_compl_right.mono_right hwg) (H u) (sub u)
    (by have := has u; omega) ((card_le_card (sub u)).trans size)
  choose Y hY using fun u => fill G V k (disjoint_compl_right.mono_right sdiff_subset) (H u) (sub u)
    (by have := has u; omega) ((card_le_card (sub u)).trans size)
  refine ⟨X,Y,fun u => (hX u).1,fun u => (hY u).1,?_⟩
  intro u v i he
  obtain ⟨hm, hc⟩ := hf u v i he
  obtain ⟨hp, ha⟩ := hw.1 _ (List.mem_toFinset.mp hm)
  have hG : f u ∩ f v ⊆ G := fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨_, hm, hx⟩)
  have eq : X u ∩ Y v = f u ∩ f v := by
    ext e
    constructor
    · intro h
      rcases mem_union.mp ((hX u).2.2 (mem_inter.mp h).1) with hu | hu <;>
        rcases mem_union.mp ((hY v).2.2 (mem_inter.mp h).2) with hv | hv
      · rcases mem_union.mp hu with ha' | hu
        · exact ha ha'
        rcases mem_union.mp hv with ha' | hv
        · exact ha ha'
        exact mem_inter.mpr ⟨(mem_inter.mp hu).1, (mem_inter.mp hv).1⟩
      · exact absurd (sub u hu) (mem_compl.mp (mem_sdiff.mp hv).1)
      · exact absurd (sub v hv) (mem_compl.mp (hwg hu))
      · exact absurd hu (mem_sdiff.mp hv).2
    · intro h
      exact mem_inter.mpr ⟨(hX u).2.1 (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp h).1, hG h⟩)),
        (hY v).2.1 (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp h).2, hG h⟩))⟩
  rw [eq]
  exact ⟨hp, hc⟩

/-- Restrict a deterministic protocol to two private encodings. -/
theorem pullback {X Y : Type*} (a b : Y → X) (t : Tree X X Bool) :
    ∃ u : Tree Y Y Bool, u.depth = t.depth ∧ ∀ x y, u.eval x y = t.eval (a x) (b y) := by
  induction t with
  | leaf o => exact ⟨.leaf o, rfl, fun _ _ => rfl⟩
  | alice f l r il ir =>
    obtain ⟨l', dl, el⟩ := il
    obtain ⟨r', dr, er⟩ := ir
    exact ⟨.alice (f ∘ a) l' r', by simp [Tree.depth, dl, dr],
      fun x y => by simp only [Tree.eval, Function.comp_apply, el, er]⟩
  | bob f l r il ir =>
    obtain ⟨l', dl, el⟩ := il
    obtain ⟨r', dr, er⟩ := ir
    exact ⟨.bob (f ∘ b) l' r', by simp [Tree.depth, dl, dr],
      fun x y => by simp only [Tree.eval, Function.comp_apply, el, er]⟩

/-- Deterministic packing lower bound on full layers. -/
theorem layer_lower (P : Finset (Finset α)) (col : Finset α → Bool) (k g : ℕ)
    (hg : Fintype.card α = 2*k+g) (t : Tree (Finset α) (Finset α) Bool)
    (ok : ∀ x y, x.card = k → y.card = k → x ∩ y ∈ P → t.eval x y = col (x ∩ y)) :
    let b := order P col k g - 1
    3^b ≤ 2^t.depth * 2^b := by
  intro b
  obtain ⟨X,Y,hx,hy,he⟩ := embedding P col k g hg
  obtain ⟨u,du,eu⟩ := pullback X Y t
  rw [← du]
  refine Rectangle.shared_index b id u ?_
  intro a b i h
  obtain ⟨hm, hc⟩ := he a b i h
  exact (eu a b).trans ((ok _ _ (hx a) (hy b) hm).trans hc)
end IntersectionProtocol.Core
