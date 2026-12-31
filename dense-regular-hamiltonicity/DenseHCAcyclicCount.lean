module

public import DenseHCThinMin

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type}

/-- Head-closed against external incoming edges. -/
def Initial (H : DGraph I) (A : Finset I) : Prop := ∀ i j, H i j → j ∈ A → i ∈ A

/-- Deleting a sink replaces summation over a topological ordering. There
are at most `|A|-1` nonempty cuts, even with parallel instances of a type. -/
theorem dag_bound {H : DGraph I} (acyclic : ∀ A, ¬ Live H A)
    (E : Finset V) (src dst : V → I) (edges : ∀ x ∈ E, H (src x) (dst x))
    (b : ℕ) (cross : ∀ A, Initial H A →
      (E.filter fun x => src x ∈ A ∧ dst x ∉ A).card ≤ b)
    (A : Finset I) (ha : Initial H A) :
    (E.filter fun x => src x ∈ A ∧ dst x ∈ A).card ≤ (A.card - 1) * b := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · simp
    have sink : ∃ i ∈ A, ∀ j ∈ A, ¬ H i j := by
      by_contra! h
      exact acyclic A ⟨ne,h⟩
    obtain ⟨i,hi,hs⟩ := sink
    let B := A.erase i
    have ini : Initial H B := by
      intro x y hxy hy
      have hy' := (mem_erase.mp hy).2
      exact mem_erase.mpr ⟨fun e => hs _ hy' (e ▸ hxy), ha _ _ hxy hy'⟩
    have step : ∀ x ∈ E, src x ∈ A → dst x ∈ A → src x ∈ B := by
      intro x hx h1 h2
      exact mem_erase.mpr ⟨fun e => hs _ h2 (e ▸ edges _ hx), h1⟩
    rcases B.eq_empty_or_nonempty with he|hne
    · have hem : (E.filter fun x => src x ∈ A ∧ dst x ∈ A) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx,h1,h2⟩ := mem_filter.mp hx
        exact notMem_empty (src x) (he ▸ step x hx h1 h2)
      rw [hem, card_empty]; exact Nat.zero_le _
    let inside := E.filter fun x => src x ∈ B ∧ dst x ∈ B
    let outside := E.filter fun x => src x ∈ B ∧ dst x ∉ B
    have sub : (E.filter fun x => src x ∈ A ∧ dst x ∈ A) ⊆ inside ∪ outside := by
      intro x hx
      obtain ⟨hx,h1,h2⟩ := mem_filter.mp hx
      have h := step _ hx h1 h2
      by_cases hy : dst x ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h,hy⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,h,hy⟩)
    have eq : (B.card - 1).succ = A.card - 1 := by
      have hb : B.card + 1 = A.card := card_erase_add_one hi
      have hp := card_pos.mpr hne
      omega
    calc
      _ ≤ inside.card + outside.card := (card_le_card sub).trans (card_union_le _ _)
      _ ≤ (B.card - 1) * b + b := Nat.add_le_add (ih B (erase_ssubset hi) ini) (cross _ ini)
      _ = _ := by rw [← Nat.succ_mul, eq]

variable [Fintype V]

/-- A bound for every cut is equivalent to bounding total positive imbalance.
This formulation avoids any choice of a sign at a zero coordinate. -/
def Imbalance (p : Labels V I) (b : ℕ) : Prop :=
  ∀ A : Finset I, (univ.filter fun i => p.row i ∈ A).card ≤
    (univ.filter fun i => p.col i ∈ A).card + b

noncomputable def highSet (K : ℕ) (p : Labels V I) (f : V → V) :=
  univ.filter fun i => heavy K p f (p.row i) (p.col (f i))

noncomputable def rare (K : ℕ) (p : Labels V I) (f : V → V) := bad p f \ highSet K p f

theorem rare_bound [Fintype I] {K : ℕ} (hk : Fintype.card I ≤ K)
    (p : Labels V I) (f : V → V) : (rare K p f).card ≤ K ^ 3 := by
  let W := fun t => (rare K p f).filter fun i => arcType p f i = t
  have bound : ∀ t, (W t).card ≤ K := by
    intro t
    rcases (W t).eq_empty_or_nonempty with he|⟨i,hi⟩
    · rw [he,card_empty]; exact Nat.zero_le _
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hr
    by_contra! h
    apply hn
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2,?_⟩
    have sub : W t ⊆ univ.filter fun j => arcType p f j = (p.row i,p.col (f i)) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans he.symm⟩
    exact le_trans h (card_le_card sub)
  have sub : rare K p f ⊆ univ.biUnion W := by
    intro i hi
    exact mem_biUnion.mpr ⟨arcType p f i, mem_univ _,mem_filter.mpr ⟨hi,rfl⟩⟩
  calc
    _ ≤ ∑ t, (W t).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _t : I × I, K := sum_le_sum fun t _ => bound t
    _ = Fintype.card I * Fintype.card I * K := by simp [Fintype.card_prod]
    _ ≤ K * K * K := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hk)
    _ = _ := by ring

theorem initial_bound {p : Labels V I} {f : V → V} {K b : ℕ}
    (hc : OneCycle f) (hb : Imbalance p b) (A : Finset I) (ha : Initial (heavy K p f) A) :
    ((highSet K p f).filter fun x => p.row x ∈ A ∧ p.col (f x) ∉ A).card ≤
      b + (rare K p f).card := by
  let X := univ.filter fun x => p.row x ∈ A
  let Y := univ.filter fun x => p.col (f x) ∈ A
  have hY : Y.image f = univ.filter fun x => p.col x ∈ A := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro hj
      obtain ⟨i,rfl⟩ := hc.surj j
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
  have hxy : X.card ≤ Y.card + b := by
    have he := hb A
    rw [← hY, card_image_of_injective _ hc.inj] at he
    exact he
  have back : Y \ X ⊆ rare K p f := by
    intro i hi
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hi
    have col := (mem_filter.mp hy).2
    have row : p.row i ∉ A := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e => row (e.symm ▸ col)⟩,
      fun h => row (ha _ _ (mem_filter.mp h).2 col)⟩
  have sub : ((highSet K p f).filter fun x => p.row x ∈ A ∧ p.col (f x) ∉ A) ⊆ X \ Y := by
    intro i hi
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,fun h => hy (mem_filter.mp h).2⟩
  have h1 := card_sdiff_add_card_inter X Y
  have h2 := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at h2
  have h3 := card_le_card back
  exact (card_le_card sub).trans (by omega)

end DenseHC.Factor
