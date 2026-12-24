module

public import Family
public import Recursion

@[expose] public section
noncomputable section
namespace SliceCore
open Classical Finset

variable {I V W F J : Type} [Field F] [Fintype I] [Nonempty I]
  [Fintype V] [Fintype W] [Fintype J] {k b r : ℕ}

/-- Rectangular slice rank on a common alphabet. -/
abbrev value (T : (I → V) → F) := Rect.rank (A := fun _ => V) T

private theorem value_spec (T : (I → V) → F) : HasRank T (value T) := by
  obtain ⟨⟨D⟩, low⟩ := Rect.has_rank (A := fun _ => V) T
  refine ⟨⟨⟨D.slot, D.factor, D.rest, D.away, D.eq_sum⟩⟩, ?_⟩
  rintro l ⟨D'⟩
  exact low l ⟨⟨D'.slot, D'.factor, D'.rest, D'.away, D'.eq_sum⟩⟩

private theorem cut_le (T : (I → V) → F) (S : I → Finset V) :
    value (restrictBox T S) ≤ value T := by
  obtain ⟨D⟩ := (Rect.has_rank (A := fun _ => V) T).1
  obtain ⟨D', _⟩ := Rect.masked (A := fun _ => V) (T := T) (slot := D.slot) ⟨D, rfl⟩ S
  exact (Rect.has_rank (A := fun _ => V) (restrictBox T S)).2 _ ⟨D'⟩

/-- Pull back along the alphabet map, then weight a distinguished coordinate. -/
private theorem weighted_le (T : (I → V) → F) (s : I) (f : W → V) (w : W → F) :
    value (fun x : I → W => w (x s) * T (f ∘ x)) ≤ value T := by
  obtain ⟨D⟩ := (value_spec T).1
  let a (j : Fin (value T)) (v : W) := if D.slot j = s then w v * D.factor j (f v)
    else D.factor j (f v)
  let c (j : Fin (value T)) (x : I → W) := if D.slot j = s then D.rest j (f ∘ x)
    else w (x s) * D.rest j (f ∘ x)
  refine (value_spec _).2 _ ⟨⟨D.slot, a, c, ?_, ?_⟩⟩
  · intro j x y h
    have eq := D.away j (f ∘ x) (f ∘ y) (fun i hi => congrArg f (h i hi))
    by_cases e : D.slot j = s
    · simp only [c, e, ite_true, eq]
    · simp only [c, ite_eq_right e, eq, h s (Ne.symm e)]
  · intro x
    rw [D.eq_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases e : D.slot j = s
    · simp [a, c, e, mul_assoc]
    · simp [a, c, e, mul_left_comm]

private def copy (T : (I → V) → F) (s : I) (j : J) (x : I → J × V) :=
  if j = (x s).1 then T (Prod.snd ∘ x) else 0

private theorem combo (T : (I → V) → F) (s : I) (a : J → F) (ha : a ≠ 0) :
    value (fun x => ∑ j, a j * copy T s j x) = value T := by
  have eq : (fun x => ∑ j, a j * copy T s j x) =
      (fun x : I → J × V => a (x s).1 * T (Prod.snd ∘ x)) := by
    funext x
    simp [copy, mul_ite]
  rw [eq]
  refine le_antisymm (weighted_le T s Prod.snd (fun v => a v.1)) ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  change a j ≠ 0 at hj
  have rev := weighted_le (fun x : I → J × V => a (x s).1 * T (Prod.snd ∘ x)) s
    (fun v => (j, v)) (fun _ => (a j)⁻¹)
  simpa [Function.comp_def, ← mul_assoc, hj] using rev

private theorem copy_cost (T : (I → V) → F) (s : I) (S : I → Finset (J × V))
    (cost : ∀ P, HasRank (restrictBox T P) (value T) → b ≤ (P s).card)
    (high : ∀ j, value T ≤ value (restrictBox (copy T s j) S)) :
    Fintype.card J * b ≤ (S s).card := by
  have each (j : J) : b ≤ ((S s).filter fun v => v.1 = j).card := by
    let P (i : I) := if i = s then univ.filter fun v => (j,v) ∈ S s else (univ : Finset V)
    have eq : restrictBox (copy T s j) S = restrictBox (copy (restrictBox T P) s j) S := by
      funext x
      by_cases hx : ∀ i, x i ∈ S i
      · by_cases e : j = (x s).1
        · have inside (i : I) : (Prod.snd ∘ x) i ∈ P i := by
            by_cases hi : i = s
            · subst i; simpa [P, e] using hx s
            · simp [P, hi]
          simp only [restrictBox, ite_eq_left hx, copy, ite_eq_left e, ite_eq_left inside]
        · simp [restrictBox, copy, e]
      · simp [restrictBox, hx]
    have le : value (copy (restrictBox T P) s j) ≤ value (restrictBox T P) := by
      unfold copy
      simpa [ite_mul] using weighted_le (restrictBox T P) s (Prod.snd : J × V → V)
        (fun v => if j = v.1 then 1 else 0)
    have lower := high j
    rw [eq] at lower
    have exactRank := le_antisymm (cut_le T P) (lower.trans ((cut_le _ S).trans le))
    have h := value_spec (restrictBox T P)
    rw [exactRank] at h
    apply (cost P h).trans
    apply card_le_card_of_injOn (fun v => (j, v))
    · intro v hv
      simpa [P] using hv
    · exact (fun _ _ _ _ e => (Prod.mk.inj e).2)
  calc
    _ = ∑ _j : J, b := by simp
    _ ≤ ∑ j : J, ((S s).filter fun v => v.1 = j).card := sum_le_sum fun j _ => each j
    _ = (S s).card := (card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := S s) (t := univ) fun _ _ => mem_univ _).symm

/-- Even when every nonzero combination has exactly rank k, preserving the
threshold for the whole family forces the full linear multiplier. -/
theorem Hard.copies (hard : Hard F r k b) (J : Type) [Fintype J] :
    ∃ (V : Type) (_ : Fintype V) (T : J → (Fin (r+1) → V) → F),
      (∀ a : J → F, a ≠ 0 → value (fun x => ∑ j, a j * T j x) = k) ∧
      ∀ S : Fin (r+1) → Finset V,
        (∀ a : J → F, a ≠ 0 → k ≤ value (restrictBox (fun x => ∑ j, a j * T j x) S)) →
        Fintype.card J * b ≤ (S (Fin.last r)).card := by
  obtain ⟨V, inst, G, rank, _, cost⟩ := hard
  have eq := le_antisymm ((value_spec _).2 _ rank.1) (rank.2 _ (value_spec _).1)
  refine ⟨J × V, inferInstance, copy (G.table F) (Fin.last r), fun a ha =>
    (combo _ _ a ha).trans eq, ?_⟩
  intro S high
  apply copy_cost (G.table F) (Fin.last r) S
  · intro P h
    rw [eq, ← Support.table_box] at h
    exact cost P h
  · intro j
    have ne : (fun i : J => if i = j then (1 : F) else 0) ≠ 0 := by
      intro h
      simpa using congrFun h j
    simpa [ite_mul, eq] using high _ ne

#print axioms Hard.copies
end SliceCore
