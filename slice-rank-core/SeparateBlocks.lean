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
  [Infinite F] [Fintype J] {A : Finset I} {t b : ℕ}

private theorem direction (G : J → System A V F t) (T : J → Table I V F)
    (dep : ∀ j, On A (T j)) (s : I) (X : Finset V) (u : V) (hu : u ∈ X)
    (sep : Separates (A.erase s) V F t b)
    (large : (t+1) * b ^ ((A.erase s).card / 2) < X.card) :
    ∃ a : V → F, a u = 1 ∧ (∀ v ∉ X, a v = 0) ∧ ∀ j, (G j).Safe s (T j) (dep j) a := by
  let L j := (G j).equations s (T j) (dep j)
  let N j := ((G j).localPart s).space
  have pivot (j : J) : ∃ z ∈ X, ∀ w : Table I V F,
      (fun v => if v = z then w else 0) ∈ L j → w ∈ N j := by
    by_contra! bad
    obtain ⟨D, C, U, sub, hc, he, diag⟩ := (G j).critical_rows s (T j) (dep j) X bad
    have cap := diagonal_cap sep ((G j).localPart s) D sub C U hc he diag
    rw [Fintype.card_coe] at cap
    exact large.not_ge cap
  obtain ⟨a, supp, nz, good⟩ := avoid_directions X ⟨u, hu⟩ L N pivot
    (fun j => (G j).local_equations s (T j) (dep j))
  refine ⟨fun v => (a u)⁻¹ * a v, inv_mul_cancel₀ (nz u hu),
    fun v hv => by simp [supp v hv], ?_⟩
  intro j w hw
  apply good j w
  simpa only [Pi.smul_def, smul_smul, ← mul_assoc, mul_inv_cancel₀ (nz u hu), one_mul]
    using (L j).smul_mem (a u) hw

omit [Field F] [Nonempty V] [Infinite F] in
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

/-- The same maps separate any finite list of failures, even for different generators. -/
theorem simultaneous (A : Finset I) (t : ℕ) : Separates A V F t ((t+1) ^ degree A.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro J _ G T dep bad
    let R (S : I → Finset V) := ∃ P : Sketch A V F, P.Small S ∧
      ∀ j, P.act A (T j) ∉ (P.image (G j)).space
    have full : R (fun _ => Finset.univ) :=
      ⟨Sketch.ident, by intro D _ f _ x _ i _; exact Finset.mem_univ _, bad⟩
    suffices ∃ S, (∀ i ∈ A, (S i).card ≤ (t+1) ^ degree A.card) ∧ R S by
      obtain ⟨S, size, P, small, keep⟩ := this
      exact ⟨P, S, size, small, keep⟩
    apply minimum_box R full
    rintro S ⟨P, small, keep⟩ s hs large
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt large)
    have cap : (t+1) * ((t+1) ^ degree (A.erase s).card) ^ ((A.erase s).card / 2) < (S s).card := by
      have card : A.card = (A.erase s).card + 1 := (Finset.card_erase_add_one hs).symm
      rw [card, degree, pow_add, pow_one, pow_mul] at large
      exact large
    obtain ⟨a, one, supp, safe⟩ := direction (fun j => P.image (G j)) (fun j => P.act A (T j))
      (fun j => P.localize (Finset.Subset.refl _) (dep j)) s (S s) u hu
      (ih _ (Finset.erase_ssubset hs)) cap
    refine ⟨u, hu, P.chain (project A s u a), smaller_sketch P small s u a one supp, fun j => ?_⟩
    rw [image_chain]
    change (project A s u a).act A (P.act A (T j)) ∉ _
    exact (P.image (G j)).safe_project s (P.act A (T j))
      (P.localize (Finset.Subset.refl _) (dep j)) (keep j) hs a (safe j) u
      (project A s u a) (project_apply A s u a)

#print axioms direction
#print axioms minimum_box
#print axioms simultaneous
end SliceCore.Block
