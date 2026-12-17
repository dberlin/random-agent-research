module
public import Seeds

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset Module
open scoped Classical
variable {m D h : ℕ} {R J A : Finset (Fin m)} {E : Type} [Field E] [CharP E 2] [Algebra Bit E]
variable (e : Encoding m D E)

def kernel (s : Seed D) (y : Cube m) (R J : Finset (Fin m)) : Submodule Bit (Side R) where
  carrier := {x | ∀ z : Side J, tri e s (ext0 R x) (ext0 J z) y = 0}
  zero_mem' := by intro z; simp [tri_eq, cross, lin]
  add_mem' := by intro x x' hx hx' z; rw [map_add, tri_add, hx z, hx' z, add_zero]
  smul_mem' := by
    intro a x hx z
    rcases bitCases a with ha|ha
    · simp [ha, tri_eq, cross, lin]
    · rw [ha, one_smul]; exact hx z

theorem many_kernel {s : Seed D} {y : Cube m}
    (big : 2^h ≤ Fintype.card (kernel e s y R J)) :
    ∃ v : Fin h → Side R, LinearIndependent Bit v ∧ ∀ w : Fin h → Side J, test e s y v w = 0 := by
  let K := kernel e s y R J
  have hdim : h ≤ finrank Bit K := by
    rw [card_eq_pow_finrank (K := Bit), ZMod.card] at big
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp big
  let v := finBasis Bit K ∘ Fin.castLE hdim
  have hv : LinearIndependent Bit v :=
    (finBasis Bit K).linearIndependent.comp _ (Fin.castLE_injective hdim)
  refine ⟨K.subtype ∘ v, hv.map' _ (LinearMap.ker_eq_bot.mpr K.injective_subtype), fun w => ?_⟩
  exact sum_eq_zero fun i _ => (v i).property (w i)

theorem union_bound {S I : Type} [Fintype S] [Fintype I] (P : S → Prop) [DecidablePred P] (Q : I → S → Prop)
    [∀ i, DecidablePred (Q i)]
    (b c : ℕ) (small : Fintype.card I ≤ 2^c) (cover : ∀ s, P s → ∃ i, Q i s)
    (each : ∀ i, (univ.filter (Q i)).card * 2^(b+c) ≤ Fintype.card S) :
    (univ.filter P).card * 2^b ≤ Fintype.card S := by
  have sub : univ.filter P ⊆ univ.biUnion (fun i => univ.filter (Q i)) := by
    intro s hs
    obtain ⟨i, hi⟩ := cover s (mem_filter.mp hs).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^c by positivity)
  rw [mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun i _ => each i).trans ?_
  simpa [mul_comm] using Nat.mul_le_mul_left (Fintype.card S) small

theorem fixed_split {y : Cube m} (hy : y ≠ 0) (hz : ∀ i ∈ R ∪ J, y i = 0)
    (dis : Disjoint R J) (hm : 1 ≤ m) (hd : 11*m ≤ D)
    (hj : 7*m ≤ J.card*h) (hr : R.card*h ≤ 2*m) :
    (univ.filter fun s => 2^h ≤ Fintype.card (kernel e s y R J)).card * 2^(4*m) ≤
      Fintype.card (Seed D) := by
  refine union_bound (fun s => 2^h ≤ Fintype.card (kernel e s y R J))
    (fun (v : Fin h → Side R) s => LinearIndependent Bit v ∧
    ∀ w : Fin h → Side J, test e s y v w = 0) (4*m) (2*m) ?_ ?_ ?_
  · rw [Fintype.card_fun, card_side, Fintype.card_fin, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hr
  · exact fun _ => many_kernel e
  · intro v
    rw [show 4*m+2*m=6*m by omega]
    by_cases hv : LinearIndependent Bit v
    · simpa [hv] using fixed_frame e hy hz dis hv hm hd hj
    · simp [hv]

def probes (m a : ℕ) := 8*m/a+1

theorem split_sizes (ha : 0 < A.card) (hr : R.card = A.card/8) (hj : J.card = A.card - R.card) :
    7*m ≤ J.card * probes m A.card ∧ R.card * probes m A.card ≤ 2*m := by
  have h1 := Nat.div_add_mod (8*m) A.card
  have h2 := Nat.mod_lt (8*m) ha
  have h3 : A.card ≤ m := by simpa using card_le_univ A
  have h4 : 8*m ≤ A.card * probes m A.card ∧ A.card * probes m A.card ≤ 9*m := by
    simp only [probes, mul_add, mul_one]; omega
  constructor
  · have h5 := Nat.mul_le_mul_right (probes m A.card) (show 7*A.card ≤ 8*J.card by omega)
    rw [mul_assoc, mul_assoc] at h5; omega
  · have h5 := Nat.mul_le_mul_right (probes m A.card) (show 8*R.card ≤ A.card by omega)
    rw [mul_assoc] at h5; omega

/-- A small polar kernel on every tested split of a free side and every
nonzero exterior difference. The split is allowed to depend on the side. -/
def Good (s : Seed D) : Prop := ∀ (A : Finset (Fin m)) (y : Cube m),
  0 < A.card → y ≠ 0 → (∀ i ∈ A, y i = 0) →
  ∃ R ⊆ A, R.card = A.card/8 ∧ Fintype.card (kernel e s y R (A \ R)) < 2^probes m A.card

/-- At most a `2^(-2m)` fraction of seed pairs fail simultaneously. -/
theorem simultaneous (hm : 1 ≤ m) (hd : 11*m ≤ D) :
    (univ.filter fun s => ¬ Good e s).card * 2^(2*m) ≤ Fintype.card (Seed D) := by
  let Q := fun (p : Finset (Fin m) × Cube m) (s : Seed D) =>
    0 < p.1.card ∧ p.2 ≠ 0 ∧ (∀ i ∈ p.1, p.2 i = 0) ∧
    ∀ R ⊆ p.1, R.card = p.1.card/8 → 2^probes m p.1.card ≤ Fintype.card (kernel e s p.2 R (p.1 \ R))
  refine union_bound (fun s => ¬ Good e s) Q (2*m) (2*m) ?_ ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, card_cube, ← pow_add, two_mul]
  · intro s hs; unfold Good at hs; push Not at hs
    obtain ⟨A,y,ha,hy,hz,h⟩ := hs
    exact ⟨(A,y),ha,hy,hz,h⟩
  · rintro ⟨A,y⟩
    rw [show 2*m+2*m=4*m by omega]
    by_cases h : 0 < A.card ∧ y ≠ 0 ∧ ∀ i ∈ A, y i = 0
    · obtain ⟨R,hu⟩ := powersetCard_nonempty.mpr (Nat.div_le_self A.card 8)
      obtain ⟨hR,hr⟩ := mem_powersetCard.mp hu
      obtain ⟨hj,hr'⟩ := split_sizes h.1 hr (card_sdiff_of_subset hR)
      have hz : ∀ i ∈ R ∪ (A \ R), y i = 0 := fun i hi =>
        h.2.2 i ((mem_union.mp hi).elim (@hR i) (fun h' => (mem_sdiff.mp h').1))
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
        (fixed_split e h.2.1 hz disjoint_sdiff_self_right hm hd hj hr')
      intro s hs; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2.2.2 R hR hr⟩
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
        (show (∅ : Finset (Seed D)).card * 2^(4*m) ≤ Fintype.card (Seed D) by simp)
      intro s hs
      obtain ⟨ha,hy,hz,_⟩ := (mem_filter.mp hs).2
      exact (h ⟨ha,hy,hz⟩).elim

#print axioms simultaneous
end BooleanTransfer
