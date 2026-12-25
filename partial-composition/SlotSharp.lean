module
public import SlotDistribution
public import SlotCloudSigns
public import SlotPolynomial
public import SlotMaximum
public import SlotQuadratic

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {S G A : Type} [Fintype S] [Fintype G] [Fintype A]

private theorem retained_lower [Nonempty G] [Nonempty S] [Nonempty A] {D : ℕ}
    (room : 1152 * D ^ 2 ≤ Fintype.card A) (groups : D ≤ Fintype.card G)
    (slots : D ≤ 2 * Fintype.card S) (tight : 2 * Fintype.card S ≤ D + 1) :
    D ≤ sdeg (ordinary _) (gate S G A) := by
  by_contra! bad
  let a := 2 / (Fintype.card A : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have size : 1152 * (D:ℝ)^2 ≤ (Fintype.card A:ℝ) := by exact_mod_cast room
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have top : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have lo : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α:=S)
  have hi : 2 * (Fintype.card S : ℝ) ≤ D + 1 := by exact_mod_cast tight
  have quad : 4 * (Fintype.card S : ℝ) * (Fintype.card S - 1 : ℝ) ≤ (D:ℝ)^2 := by
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ 2 * (Fintype.card S : ℝ) - 1)
      (by positivity : 0 ≤ (D:ℝ)) |>.mpr (by linarith)]
  obtain ⟨C⟩ := cloud_exists (G:=G) (A:=A) ha (by
    unfold a; rw [← mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ (by positivity)])
  obtain ⟨p,deg,sign⟩ := sign_spec (gate S G A)
  obtain ⟨Q,hc,agree,_,weighted⟩ := cloud_polynomial C (bad.trans_le groups) deg.neg
  obtain ⟨positive,negative⟩ := cloud_signs C ha sign agree
  apply Triangle.weighted_impossible weighted (bad.trans_le slots) hc positive negative ha top
  · unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · unfold a
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- Discarding slots means fixing every extra row to zero. -/
private theorem fewer_slots [Nonempty G] (T : Finset S) :
    sdeg (ordinary _) (gate ↥T G A) ≤ sdeg (ordinary _) (gate S G A) := by
  let pad (x : Cube (↥T × G × A)) (i : S × G × A) :=
    if h : i.1 ∈ T then x (⟨i.1,h⟩,i.2) else false
  obtain ⟨p,d,sign⟩ := sign_spec (gate S G A)
  have pull := d.subst (y:=(ordinary (↥T × G × A)).coord) (a:=1) pad (by
    intro i; by_cases h : i.1 ∈ T
    · simp only [Bits.coord,ordinary,bit,id_eq,pad,dite_eq_left h]
      exact Deg.var (x:=(ordinary (↥T × G × A)).coord) (⟨i.1,h⟩,i.2)
    · simp only [Bits.coord,ordinary,bit,id_eq,pad,dite_eq_right h]; exact Deg.constant _)
  rw [mul_one] at pull
  apply sdeg_le pull; intro x b h
  have keep (i : ↥T) : atSlot (pad x) i.val = atSlot x i := by
    funext j; simp [atSlot,pad,i.property]
  have clear (i : S) (hi : i ∉ T) : dead (atSlot (pad x) i) :=
    ⟨Classical.choice ‹Nonempty G›,fun _ => by simp [atSlot,pad,hi]⟩
  apply sign (pad x) b
  cases b with
  | false =>
    apply gate_false.mpr; intro i; by_cases hi : i ∈ T
    · rw [keep ⟨i,hi⟩]; exact gate_false.mp h _
    exact clear i hi
  | true =>
    obtain ⟨i,z,e,rest⟩ := gate_true.mp h
    refine gate_true.mpr ⟨i.val,z,(keep i).trans e,?_⟩
    intro j hj; by_cases h' : j ∈ T
    · rw [keep ⟨j,h'⟩]; exact rest _ (fun eq => hj (congrArg Subtype.val eq))
    exact clear j h'

/-- Exact strict sign degree for every number of slots and groups, including odd counts. -/
theorem sharp_gate (room : 1152 * min (Fintype.card G) (2 * Fintype.card S) ^ 2 ≤
    Fintype.card A) :
    sdeg (ordinary _) (gate S G A) = min (Fintype.card G) (2 * Fintype.card S) := by
  apply le_antisymm
  · refine le_min ?_ quadratic_ceiling
    obtain ⟨p,d,h⟩ := exact_gate (S:=S) (G:=G) (A:=A)
    apply sdeg_le d; intro x b hx; rw [h _ _ hx,← sq,sgn_sq]; norm_num
  by_cases hg : Fintype.card G = 0
  · simp [hg]
  by_cases hs : Fintype.card S = 0
  · simp [hs]
  let _ : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  let D := min (Fintype.card G) (2 * Fintype.card S)
  have dp : 0 < D := by unfold D; omega
  change 1152 * D ^ 2 ≤ Fintype.card A at room
  let _ : Nonempty A := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) room)
  have slots : D ≤ 2 * Fintype.card S := min_le_right _ _
  obtain ⟨T,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset S))
    (show (D+1)/2 ≤ (univ : Finset S).card by rw [card_univ]; omega)
  have count : Fintype.card ↥T = (D+1)/2 := (Fintype.card_coe T).trans size
  let _ : Nonempty ↥T := Fintype.card_pos_iff.mp (by omega)
  exact (retained_lower (S:=↥T) room (min_le_left _ _) (by omega) (by omega)).trans
    (fewer_slots T)

#check sharp_gate
#print axioms sharp_gate
end
end PartialComposition.Secret.Linear.Slot
