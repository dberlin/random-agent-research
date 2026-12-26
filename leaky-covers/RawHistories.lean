module

public import GrowingErosion

@[expose] public section
noncomputable section
namespace LeakyCovers.RawHistories
open Finset IteratedErosion GrowingErosion Filter
open scoped Classical

/-! Corollary 7.1. Enumerate the full coefficient array before testing any
coordinate. The filter removes histories, never duplicate erased sets. -/

abbrev Raw (J : Type*) (h L : ℕ) := Fin L → FieldMenu.Coeff J h

theorem raw_count (J : Type*) [Fintype J] (h L : ℕ) :
    Fintype.card (Raw J h L) = Fintype.card J ^ ((h+1)*L) := by
  simp only [Raw, FieldMenu.Coeff, Fintype.card_fun, Fintype.card_fin, ← pow_mul]

section Filter
variable {J : Type*} [Field J] {q h L : ℕ} (nodes : Fin q ↪ J)

def valid (w : Raw J h L) : Prop :=
  ∀ i, Function.Injective (FieldMenu.output nodes (w i))

/-- Attach the witness for each coordinate separately. The inverse forgets
only those witnesses, not the coefficients or their order. -/
def trialsEquiv (h L : ℕ) : {w : Raw J h L // valid nodes w} ≃ Trials nodes h L where
  toFun w i := ⟨w.val i, w.property i⟩
  invFun u := ⟨fun i => (u i).val, fun i => (u i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype J] [DecidableEq J] {U : Type*} [Fintype U] [LinearOrder U]
  (rank : J ≃ Fin (Fintype.card J)) (fit : Fintype.card J ≤ Fintype.card U)

def accepted (h L : ℕ) : Finset (Raw J h L) := univ.filter (valid nodes)

/-- Evaluate directly on coefficients, installing each image on the first
available sites. No injectivity witness is used to compute the cut. -/
def rawCut (w : Raw J h L) : Finset U :=
  IteratedErosion.cut (fun c => univ.image (FieldMenu.output nodes c)) (first rank fit) w

private theorem run_eq (u : Trials nodes h L) (p : List (FieldMenu.Coeff J h))
    (p' : List (FieldMenu.Kept nodes h)) (E : Finset U) :
    run (fun c => univ.image (FieldMenu.output nodes c)) (first rank fit) L p E
      (fun i => (u i).val) =
    run (FieldMenu.cut nodes) (first rank fit) L p' E u := by
  induction L generalizing p p' E with
  | zero => rfl
  | succ l ih =>
    rw [run, run]
    exact ih (Fin.tail u) ((u 0).val :: p) (u 0 :: p')
      (E ∪ (FieldMenu.cut nodes (u 0)).map (first rank fit p' E))

theorem cut_eq_trimmed (w : {w : Raw J h L // valid nodes w}) :
    rawCut nodes rank fit w.val = trimmed nodes rank fit (trialsEquiv nodes h L w) :=
  run_eq nodes rank fit (trialsEquiv nodes h L w) [] [] ∅

/-- Reindex any additive statistic on the actual cuts, not just their support. -/
theorem sum_cuts (h L : ℕ) {R : Type*} [AddCommMonoid R] (g : Finset U → R) :
    ∑ w ∈ accepted nodes h L, g (rawCut nodes rank fit w) =
    ∑ u : Trials nodes h L, g (trimmed nodes rank fit u) := by
  rw [sum_subtype (p := valid nodes) _ (by simp [accepted])]
  refine Eq.trans ?_ ((trialsEquiv nodes h L).sum_comp fun u => g (trimmed nodes rank fit u))
  exact sum_congr rfl fun w _ => congrArg g (cut_eq_trimmed nodes rank fit w)

theorem cut_multiplicity (h L : ℕ) (E : Finset U) :
    ((accepted nodes h L).filter fun w => rawCut nodes rank fit w = E).card =
    (univ.filter fun u : Trials nodes h L => trimmed nodes rank fit u = E).card := by
  rw [card_filter, card_filter]
  exact sum_cuts nodes rank fit h L (fun D => if D = E then 1 else 0)

theorem score_eq_total {Z : Type*} [Fintype Z] (f : Z → (U → Bool) → Bool)
    (w : {w : Raw J h L // valid nodes w}) :
    ∑ v ∈ accepted nodes h L,
      PairScore.count f (rawCut nodes rank fit v) (rawCut nodes rank fit w.val) =
    total nodes rank fit f (trialsEquiv nodes h L w) := by
  rw [cut_eq_trimmed nodes rank fit w]
  exact sum_cuts nodes rank fit h L (fun D =>
    PairScore.count f D (trimmed nodes rank fit (trialsEquiv nodes h L w)))

/-- Pad the actual ordered comparisons to include all rejected histories
on both sides. This counts slots, not queries executed on rejected cuts. -/
theorem queries_le_slots (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (space : q*L + Fintype.card J ≤ Fintype.card U)
    {Z : Type*} [Fintype Z] {z : ℕ} (hz : Fintype.card Z = 2^z) :
    queries nodes rank fit Z h L ≤
      Fintype.card (Raw J h L)^2 * 2^(z + Fintype.card U - q*L + 1) := by
  rw [pair_evaluations nodes rank fit hh room space hz, raw_count]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (trimmed_count nodes hh room L).2.2 2)

end Filter

variable {C l n : ℕ} {a : ℝ}

/-- `P` counts every coefficient array, including those with collisions.
The growing schedule pays for the square of this unfiltered count. -/
theorem pair_slots (ok : Conditions C a l) {J : Type*} [Fintype J]
    (fieldSize : Fintype.card J = M l) (hn : 2^l ≤ n) :
    Fintype.card (Raw J (h l) (steps C a l))^2 * 2^(n - removed C a l + 1) ≤
      2^(n - target C a l / 4) := by
  have bits : Fintype.card J ≤ 2^l := by
    rw [fieldSize, M]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have gap : 2*(l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    schedule_gap ok.positive ok.scale ok.large ok.cheap
  have width : removed C a l ≤ n :=
    (rounded_size (s := target C a l) ok.positive).1.trans
      ((Nat.le_add_right _ _).trans (ok.space.trans hn))
  rw [raw_count]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left bits _) 2)).trans
  rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_assoc l _ 2]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem eventual_pair_slots (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∀ (J : Type*) (_ : Fintype J), Fintype.card J = M l →
      ∀ n : ℕ, 2^l ≤ n →
        Fintype.card (Raw J (h l) (steps C a l))^2 * 2^(n - removed C a l + 1) ≤
          2^(n - target C a l / 4) := by
  filter_upwards [eventual_conditions C ap al] with l ok
  exact fun _ _ fieldSize _ hn => pair_slots ok fieldSize hn

#check trialsEquiv
#print axioms trialsEquiv
#check cut_eq_trimmed
#print axioms cut_eq_trimmed
#check sum_cuts
#print axioms sum_cuts
#check cut_multiplicity
#print axioms cut_multiplicity
#check score_eq_total
#print axioms score_eq_total
#check queries_le_slots
#print axioms queries_le_slots
#check raw_count
#print axioms raw_count
#check pair_slots
#print axioms pair_slots
#check eventual_pair_slots
#print axioms eventual_pair_slots

end LeakyCovers.RawHistories
