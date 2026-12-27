module

public import RankSparse

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset

variable {k : ℕ} {J X F : Type*} [Field F] [Fintype X] [Fintype J]

/-- Data chosen before exposing any of the fresh sides. `allow` denotes
admissibility of the ordinary slots. -/
structure Frame (E : System k J X F) (allow : (Fin k → Set X) → Prop) where
  B : Fin k → Block J X
  z : Fin k → X → F
  C : Fin k → Set X
  L : Finset X
  ok : allow C
  grow : ∀ i x, x ∈ C i → x ∈ L
  card : L.card ≤ k * (k + 2) * Fintype.card J
  support : System.Supported C z
  solves : E.Solves (RingHom.id F) z
  old : ∀ i l, (B i).v l ∈ C i
  size : ∀ i, (B i).n ≤ Fintype.card J
  unit : ∀ i, ((B i).mat (E.M (RingHom.id F) z i)).det ≠ 0
  max : ∀ A, allow A → ∀ w, System.Supported A w → E.Solves (RingHom.id F) w →
    ∀ i, (∀ j, j < i → width (E.M (RingHom.id F) w j) (A j) = (B j).n) →
      width (E.M (RingHom.id F) w i) (A i) ≤ (B i).n

theorem frame (E : System k J X F) (allow : (Fin k → Set X) → Prop)
    (empty : allow (fun _ => ∅)) (mono : ∀ A, allow A → ∀ C, (∀ i, C i ⊆ A i) → allow C) :
    Nonempty (Frame E allow) := by
  let Y := (Fin k → Set X) × (Fin k → X → F)
  let good (y : Y) := allow y.1 ∧ System.Supported y.1 y.2 ∧ E.Solves (RingHom.id F) y.2
  let rank (i : Fin k) (y : Y) := width (E.M (RingHom.id F) y.2 i) (y.1 i)
  have zero : good ((fun _ => ∅),0) := by
    refine ⟨empty,fun _ _ _ => rfl,?_⟩
    intro j
    exact sum_eq_zero fun y _ => by
      obtain ⟨i,hi⟩ := E.nonempty j
      rw [prod_eq_zero hi (by rfl),mul_zero]
  obtain ⟨⟨A,w⟩,⟨ok,support,sol⟩,best⟩ := maximize univ _ rank (fun _ => Fintype.card J)
    (fun _ _ => width_bound _ _) good zero
  choose u v hv det using fun i => minor (E.M (RingHom.id F) w i) (A i)
  let B (i : Fin k) : Block J X := ⟨rank i (A,w),u i,v i⟩
  have size (i : Fin k) : (B i).n ≤ Fintype.card J := width_bound _ _
  have sumsize : ∑ i, (B i).n ≤ k * Fintype.card J := by
    simpa using sum_le_sum (s := univ) (fun i _ => size i)
  have ne : E.witness B (RingHom.id F) w ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => det i)
  obtain ⟨z,hz,solz,hne,small⟩ := E.sparse B A w support sol ne univ
  choose P card off using fun i => small i (mem_univ _)
  let c (i : Fin k) := (P i ∪ univ.image (B i).v).filter (· ∈ A i)
  have cap (i : Fin k) : (c i).card ≤ (k+2) * Fintype.card J := by
    apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    have aux : (univ.image (B i).v).card ≤ Fintype.card J :=
      card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact size i)
    rw [Nat.add_mul]
    have h := card i
    omega
  let C (i : Fin k) := (↑(c i) : Set X)
  let L := univ.biUnion c
  refine ⟨⟨B,z,C,L,mono A ok C (fun i _ h => (mem_filter.mp h).2),
    fun i _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩,?_,?_,solz,?_,size,
    fun i => prod_ne_zero_iff.mp hne i (mem_univ _),?_⟩⟩
  · apply card_biUnion_le.trans
    simpa [Nat.mul_assoc] using sum_le_sum (s := univ) (fun i _ => cap i)
  · intro i x h
    by_cases hx : x ∈ A i
    · exact off i x fun hp => h (mem_filter.mpr ⟨mem_union_left _ hp,hx⟩)
    · exact hz i x hx
  · intro i l
    exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)),hv i l⟩
  · intro D hd y hy hsol i earlier
    exact best i (mem_univ _) (D,y) ⟨hd,hy,hsol⟩ (fun j _ lt => (earlier j lt).symm)

end PartitionRank.Chart
end
