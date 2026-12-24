module

public import CriticalRows
public import AxisSketch
public import AvoidDirections
public import DiagonalCap

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- Exponents for the linear images, before taking the product of their widths. -/
def degree : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + degree n * (n / 2)

variable {I V F J : Type} [Field F] [Fintype I] [Fintype V] [Nonempty V]
  [Fintype J] {A : Finset I} {t b : ℕ}

private theorem direction (B : Subfield F) [Infinite B]
    (G : J → System A V F t) (T : J → Table I V F)
    (dep : ∀ j, On A (T j)) (s : I) (X : Finset V) (u : V) (hu : u ∈ X)
    (sep : Separates (A.erase s) V F t b)
    (large : (t+1) * b ^ ((A.erase s).card / 2) < X.card) :
    ∃ a : V → F, (∀ v, a v ∈ B) ∧ a u = 1 ∧ (∀ v ∉ X, a v = 0) ∧
      ∀ j, (G j).Safe s (T j) (dep j) a := by
  have : Infinite F := Infinite.of_injective (Subtype.val : B → F) Subtype.val_injective
  let L j := (G j).equations s (T j) (dep j)
  let N j := ((G j).localPart s).space
  have pivot (j : J) : ∃ z ∈ X, ∀ w : Table I V F,
      (fun v => if v = z then w else 0) ∈ L j → w ∈ N j := by
    by_contra! bad
    obtain ⟨D, C, U, sub, hc, he, diag⟩ := (G j).critical_rows s (T j) (dep j) X bad
    have cap := diagonal_cap sep ((G j).localPart s) D sub C U hc he diag
    rw [Fintype.card_coe] at cap
    exact large.not_ge cap
  obtain ⟨a, mem, supp, nz, good⟩ := avoid_directions B X ⟨u, hu⟩ L N pivot
    (fun j => (G j).local_equations s (T j) (dep j))
  refine ⟨fun v => (a u)⁻¹ * a v, fun v => B.mul_mem (B.inv_mem (mem u)) (mem v),
    inv_mul_cancel₀ (nz u hu), fun v hv => by simp [supp v hv], ?_⟩
  intro j w hw
  apply good j w
  simpa only [Pi.smul_def, smul_smul, ← mul_assoc, mul_inv_cancel₀ (nz u hu), one_mul]
    using (L j).smul_mem (a u) hw

omit [Field F] [Nonempty V] in
theorem minimum_box (R : (I → Finset V) → Prop) (full : R (fun _ => Finset.univ))
    (b : ℕ) (step : ∀ S, R S → ∀ s ∈ A, b < (S s).card →
      ∃ u ∈ S s, R (Function.update S s ((S s).erase u))) :
    ∃ S, (∀ i ∈ A, (S i).card ≤ b) ∧ R S := by
  let boxes := Finset.univ.filter R
  obtain ⟨S, mem, least⟩ := boxes.exists_min_image (fun S => ∑ i, (S i).card)
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, full⟩⟩
  have good := (Finset.mem_filter.mp mem).2
  refine ⟨S, fun s hs => le_of_not_gt fun large => ?_, good⟩
  obtain ⟨u, hu, next⟩ := step S good s hs large
  refine (least _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, next⟩)).not_gt ?_
  apply Finset.sum_lt_sum
  · intro i _
    by_cases e : i = s
    · subst i; rw [Function.update_self]; exact Finset.card_le_card (Finset.erase_subset _ _)
    · rw [Function.update_of_ne e]
  · exact ⟨s, Finset.mem_univ s, by rw [Function.update_self]; exact Finset.card_erase_lt_of_mem hu⟩

/-- Separate all failures with a sketch preserving tables valued in the infinite subfield `B`. -/
theorem simultaneous_over (A : Finset I) (t : ℕ) (B : Subfield F) [Infinite B]
    {J : Type} [Fintype J] (G : J → System A V F t) (T : J → Table I V F)
    (dep : ∀ j, On A (T j)) (bad : ∀ j, T j ∉ (G j).space) :
    ∃ (P : Sketch A V F) (S : I → Finset V), (∀ i ∈ A, (S i).card ≤ (t+1) ^ degree A.card) ∧
      P.Small S ∧ (∀ j, P.act A (T j) ∉ (P.image (G j)).space) ∧
      ∀ U : Table I V F, (∀ x, U x ∈ B) → ∀ x, P.act A U x ∈ B := by
  induction A using Finset.strongInductionOn generalizing J with
  | _ A ih =>
    let R (S : I → Finset V) := ∃ P : Sketch A V F, P.Small S ∧
      (∀ j, P.act A (T j) ∉ (P.image (G j)).space) ∧
      ∀ U : Table I V F, (∀ x, U x ∈ B) → ∀ x, P.act A U x ∈ B
    have full : R (fun _ => Finset.univ) :=
      ⟨Sketch.ident, by intro D _ f _ x _ i _; exact Finset.mem_univ _, bad, fun _ h => h⟩
    suffices ∃ S, (∀ i ∈ A, (S i).card ≤ (t+1) ^ degree A.card) ∧ R S by
      obtain ⟨S, size, P, small, keep⟩ := this
      exact ⟨P, S, size, small, keep⟩
    apply minimum_box R full
    rintro S ⟨P, small, keep, preserve⟩ s hs large
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt large)
    have cap : (t+1) * ((t+1) ^ degree (A.erase s).card) ^ ((A.erase s).card / 2) < (S s).card := by
      have card : A.card = (A.erase s).card + 1 := (Finset.card_erase_add_one hs).symm
      rw [card, degree, pow_add, pow_one, pow_mul] at large
      exact large
    have sep : Separates (A.erase s) V F t ((t+1) ^ degree (A.erase s).card) := by
      intro K _ D U on fail
      obtain ⟨Q, X, size, fit, good, _⟩ := ih _ (Finset.erase_ssubset hs) D U on fail
      exact ⟨Q, X, size, fit, good⟩
    obtain ⟨a, mem, one, supp, safe⟩ := direction B (fun j => P.image (G j))
      (fun j => P.act A (T j)) (fun j => P.localize (Finset.Subset.refl _) (dep j))
      s (S s) u hu sep cap
    refine ⟨u, hu, P.chain (project A s u a), smaller_sketch P small s u a one supp, ?_, ?_⟩
    · intro j
      rw [image_chain]
      change (project A s u a).act A (P.act A (T j)) ∉ _
      exact (P.image (G j)).safe_project s (P.act A (T j))
        (P.localize (Finset.Subset.refl _) (dep j)) (keep j) hs a (safe j) u
        (project A s u a) (project_apply A s u a)
    · intro U hU x
      change (project A s u a).act A (P.act A U) x ∈ B
      rw [project_apply, ite_eq_left hs]
      exact B.sub_mem (preserve U hU x) (B.mul_mem (mem _) (preserve U hU _))

/-- The same maps separate any finite list of failures, even for different generators. -/
theorem simultaneous [Infinite F] (A : Finset I) (t : ℕ) :
    Separates A V F t ((t+1) ^ degree A.card) := by
  have : Infinite (⊤ : Subfield F) :=
    Set.infinite_coe_iff.mpr (show ((⊤ : Subfield F) : Set F).Infinite from Set.infinite_univ)
  intro J _ G T dep bad
  obtain ⟨P, S, size, small, keep, _⟩ := simultaneous_over A t ⊤ G T dep bad
  exact ⟨P, S, size, small, keep⟩

#print axioms direction
#print axioms minimum_box
#check simultaneous_over
#print axioms simultaneous_over
#check simultaneous
#print axioms simultaneous
end SliceCore.Block
