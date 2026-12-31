module

public import DenseHCReserve

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} [Fintype V] [Fintype I] {J G : DGraph V} {p : Labels V I}
  {g : I → I} {W : Flow V} {C : ℝ} {L s : ℕ}

/-- A protected system stays wired on the fine labels in every future forest
that preserves all frozen incidences. -/
structure Protected (p : Labels V I) (F : DGraph V) (Z : Finset V) : Prop where
  held : support F ⊆ Z
  wired : ∀ Q, Forest Q → Frozen F Q Z → Wired p Q

theorem protected_start {ℓ H : ℝ} (unif : Flow.Uniform W C) (legal : Legal false G)
    (pos : ∀ i j, 0 < W i j → G i j) (hs : Fintype.card (I × I) ≤ s)
    (hℓ : 0 < ℓ) (gap : ∀ t, ℓ < Flow.weight W p t → H * ℓ ≤ Flow.weight W p t)
    (sep : 2 * ((2 * L + 3 * s : ℕ) : ℝ) < H * ℓ)
    (groups : Components (Flow.above W p ℓ) g) (hj : CertificateForest G (p.map g) L J) :
    ∃ (F : DGraph V) (Z : Finset V), Forest F ∧ Contains G F ∧ Balanced (p.map g) F ∧
      arcCount F ≤ (L : ℝ) + s ∧ Z.card ≤ 2 * L + 3 * s ∧ Protected p F Z := by
  let T := univ.filter fun t : I × I => ℓ < Flow.weight W p t
  have ts := (card_le_univ T).trans hs
  obtain ⟨B₀,h0,hcell⟩ := reserve_cells p J
  let B := support J ∪ B₀
  have sub : support J ⊆ B := subset_union_left
  have sz : B.card ≤ 2 * L + s :=
    (card_union_le _ _).trans (Nat.add_le_add (support_card hj.small) (h0.trans hs))
  have same : ∀ t ∈ T, g t.1 = g t.2 := fun _ ht => groups.link _ _ (mem_filter.mp ht).2
  have fresh : ∀ t ∈ T, ∀ D : Finset V, D.card ≤ B.card + 2 * T.card →
      ∃ x y, x ∉ D ∧ y ∉ D ∧ G x y ∧ p.row x = t.1 ∧ p.col y = t.2 := by
    intro t ht D hd
    have heavy := (mem_filter.mp ht).2
    have he : t.1 ≠ t.2 := by
      intro eq
      simp [Flow.weight,eq,hℓ.not_gt] at heavy
    have big := sep.trans_le (gap t heavy)
    rw [Flow.weight,ite_eq_right he] at big
    have le : size (fun i => i ∈ D) ≤ ((2 * L + 3 * s : ℕ) : ℝ) := by
      rw [size_nat,Nat.card_eq_fintype_card,Fintype.card_subtype]
      have eq : (univ.filter fun i => i ∈ D) = D := by ext; simp
      rw [eq]; exact Nat.cast_le.mpr (by omega)
    obtain ⟨x,y,⟨hx,hy⟩,pw,nx,ny⟩ := unif.fresh (fun i j => p.X t.1 i ∧ p.Y t.2 j)
      (fun i => i ∈ D) ((mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2)).trans_lt big)
    exact ⟨x,y,nx,ny,pos _ _ pw,hx,hy⟩
  obtain ⟨F,Z,hf,sg,bal,szF,bz,szZ,supp,fr,links⟩ := reserve_links sub hj.forest hj.actual
    legal hj.balance same fresh
  refine ⟨F,Z,hf,sg,bal,szF.trans (add_le_add hj.small (Nat.cast_le.mpr ts)),by omega,
    ⟨supp,?_⟩⟩
  intro Q hq fq
  have jq := fr.trans fq bz
  apply wired_refine groups hj.wired hq
  · intro i ni j
    have hi : i ∈ B := sub (mem_filter.mpr ⟨mem_univ _,ni⟩)
    exact ⟨jq i j (Or.inl hi),jq j i (Or.inr hi)⟩
  · intro i hi
    obtain ⟨x,hx,ix,eq⟩ := hcell i hi
    have xb : x ∈ B := mem_union_right _ hx
    exact ⟨x,⟨(jq.ends xb).mp ix.1,(jq.starts xb).mp ix.2⟩,eq⟩
  · intro a b e
    have ht : (a,b) ∈ T := mem_filter.mpr ⟨mem_univ _,e⟩
    obtain ⟨x,y,_,_,h⟩ := (links _ ht).keep fq (Subset.refl Z)
    exact ⟨x,y,h⟩

end DenseHC.Factor
