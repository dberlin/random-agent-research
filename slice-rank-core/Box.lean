module

public import Delete
public import Mix
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
noncomputable section
namespace SliceCore
open Classical MvPolynomial
variable {I V F : Type} [Field F] [Fintype I] [Fintype V] {k : ℕ}

/-- Retain original coordinates and set entries outside the box to zero. -/
def restrictBox (T : (I → V) → F) (S : I → Finset V) (x : I → V) : F :=
  if ∀ i, x i ∈ S i then T x else 0

/-- One box, chosen before the extension field, the budget and the slot list. -/
def Preserves (k : ℕ) (T : (I → V) → F) (S : I → Finset V) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (l : ℕ) (slot : Fin l → I),
    (Feasible (fun x => g (T x)) slot → Feasible (fun x => g (restrictBox T S x)) slot) ∧
    (l < k → Feasible (fun x => g (restrictBox T S x)) slot → Feasible (fun x => g (T x)) slot)

omit [Fintype V] in
private theorem erase_box (T : (I → V) → F) (S : I → Finset V) (s : I) (u : V) :
    restrictBox T (Function.update S s ((S s).erase u)) = dropRow (restrictBox T S) s u := by
  funext x
  have iff : (∀ i, x i ∈ Function.update S s ((S s).erase u) i) ↔
      x s ≠ u ∧ ∀ i, x i ∈ S i := by
    constructor
    · intro h
      have hs := h s
      rw [Function.update_self, Finset.mem_erase] at hs
      refine ⟨hs.1, fun i => ?_⟩
      by_cases e : i = s
      · subst i; exact hs.2
      · simpa only [Function.update_of_ne e] using h i
    · rintro ⟨ne, h⟩ i
      by_cases e : i = s
      · subst i; rw [Function.update_self, Finset.mem_erase]; exact ⟨ne, h s⟩
      · rw [Function.update_of_ne e]; exact h i
  unfold restrictBox dropRow
  simp only [iff]
  by_cases e : x s = u <;> simp [e]

private theorem change_field {T : (I → V) → F} {s : I} {p : V → Poly k I V F}
    (hp : ∀ c, p ⬝ᵥ generic k T s c = 0) {E : Type} [Field E] (g : F →+* E) :
    ∀ c, (fun v => MvPolynomial.map g (p v)) ⬝ᵥ generic k (fun x => g (T x)) s c = 0 := by
  intro c
  have nat (v : V) : MvPolynomial.map g (generic k T s c v) =
      generic k (fun x => g (T x)) s c v := by
    simp only [generic, ← cols_map, map_X, map_C]
  have h := congrArg (MvPolynomial.map g) (hp c)
  simpa only [dotProduct, map_sum, map_mul, nat, map_zero] using h

variable {J : Type} [Fintype J]

/-- Choose the box before the field and the coefficients of the linear combination. -/
def Joint (k : ℕ) (T : J → (I → V) → F) (S : I → Finset V) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (a : J → E) (l : ℕ) (slot : Fin l → I),
    let U := fun x => ∑ j, a j * g (T j x)
    (Feasible U slot → Feasible (restrictBox U S) slot) ∧
    (l < k → Feasible (restrictBox U S) slot → Feasible U slot)

private theorem shrink {T : J → (I → V) → F} {S : I → Finset V} (keep : Joint k T S)
    {s : I} (large : Fintype.card J * bound k (Fintype.card I - 1) < (S s).card) :
    ∃ S', Joint k T S' ∧ (∑ i, (S' i).card) < ∑ i, (S i).card := by
  rw [← words_card, ← Fintype.card_prod] at large
  let A (jc : J × Words k I) := generic k (restrictBox (T jc.1) S) s jc.2
  obtain ⟨p, hp, u, mem, ne⟩ := excess_relation A (S s) large
  refine ⟨Function.update S s ((S s).erase u), ?_, ?_⟩
  · intro E _ g a l slot
    obtain ⟨forth, back⟩ := keep E g a l slot
    let U := fun x => ∑ j, a j * g (T j x)
    have eq : (fun x => ∑ j, a j * g (restrictBox (T j) S x)) = restrictBox U S := by
      funext x
      by_cases h : ∀ i, x i ∈ S i <;> simp [restrictBox, U, h]
    have kill := generic_mix (fun j x => g (restrictBox (T j) S x)) a s
      (fun v => MvPolynomial.map g (p v))
      (fun j => change_field (T := restrictBox (T j) S) (s := s) (p := p)
        (fun c => hp (j, c)) g)
    rw [eq] at kill
    dsimp only
    rw [erase_box]
    refine ⟨fun h => delete_feasible (forth h), fun hl h => back hl ?_⟩
    have ne' : MvPolynomial.map g (p u) ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective g g.injective)).mpr ne
    exact (drop_iff kill ne' hl slot).mp h
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases e : i = s
      · subst i; rw [Function.update_self]; exact Finset.card_le_card (Finset.erase_subset _ _)
      · rw [Function.update_of_ne e]
    · exact ⟨s, Finset.mem_univ _, by rw [Function.update_self]; exact Finset.card_erase_lt_of_mem mem⟩

theorem joint_core (T : J → (I → V) → F) (k : ℕ) :
    ∃ S : I → Finset V, (∀ s, (S s).card ≤ Fintype.card J * bound k (Fintype.card I - 1)) ∧
      Joint k T S := by
  let boxes := Finset.univ.filter (Joint k T)
  have full : boxes.Nonempty := by
    refine ⟨fun _ => Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro E _ g a l slot
    have full_box (U : (I → V) → E) : restrictBox U (fun _ => Finset.univ) = U := by
      funext x
      simp [restrictBox]
    simp [full_box]
  obtain ⟨S, hS, least⟩ := boxes.exists_min_image (fun S => ∑ i, (S i).card) full
  have keep := (Finset.mem_filter.mp hS).2
  refine ⟨S, fun s => le_of_not_gt fun large => ?_, keep⟩
  obtain ⟨S', good, smaller⟩ := shrink keep large
  exact smaller.not_ge (least S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩))

theorem core (T : (I → V) → F) (k : ℕ) :
    ∃ S : I → Finset V, (∀ s, (S s).card ≤ bound k (Fintype.card I - 1)) ∧ Preserves k T S := by
  obtain ⟨S, size, keep⟩ := joint_core (fun _ : Unit => T) k
  refine ⟨S, by simpa using size, ?_⟩
  intro E _ g l slot
  have eq : (fun x => g (restrictBox T S x)) = restrictBox (fun x => g (T x)) S := by
    funext x
    simp [restrictBox, apply_ite g]
  rw [eq]
  simpa using keep E g (fun _ => 1) l slot

theorem exact_box {T : (I → V) → F} (rank : HasRank T k) :
    ∃ S : I → Finset V, (∀ s, (S s).card ≤ bound k (Fintype.card I - 1)) ∧
      HasRank (restrictBox T S) k := by
  obtain ⟨S, size, keep⟩ := core T k
  refine ⟨S, size, ?_, ?_⟩
  · obtain ⟨D⟩ := rank.1
    obtain ⟨D', _⟩ := (keep F (RingHom.id F) k D.slot).1 ⟨D, rfl⟩
    exact ⟨D'⟩
  · rintro l ⟨D⟩
    by_contra! lt
    obtain ⟨D', _⟩ := (keep F (RingHom.id F) l D.slot).2 lt ⟨D, rfl⟩
    exact lt.not_ge (rank.2 l ⟨D'⟩)

#print axioms joint_core
#print axioms core
#print axioms exact_box
end SliceCore
