module
public import SlotDistribution
public import SlotCloudSigns
public import SlotPolynomial
public import SlotPin
public import SlotFace
public import SlotQuadratic

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {S G A : Type} [Fintype S] [Fintype G] [Fintype A]

private theorem small_lower [Nonempty G] [Nonempty S] [Nonempty A]
    (room : 1024 * Fintype.card G ^ 3 ≤ Fintype.card A) (few : Fintype.card S ≤ Fintype.card G) :
    min (Fintype.card G) (2 * Fintype.card S) ≤ sdeg (ordinary _) (gate S G A) := by
  by_contra! bad
  obtain ⟨low,small⟩ := lt_min_iff.mp bad
  let k := Fintype.card G
  have hk : 0 < k := Fintype.card_pos
  let a := 2 / (Fintype.card A : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have size : 1024 * (k:ℝ)^3 ≤ (Fintype.card A:ℝ) := by exact_mod_cast room
  have fit : a * (512*(k:ℝ)^3) ≤ 1 := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [size]
  have top : a ≤ 1 := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact (le_mul_of_one_le_right ha.le (show (1:ℝ) ≤ 512*(k:ℝ)^3 by
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h))).trans fit
  obtain ⟨C⟩ := cloud_exists (G:=G) (A:=A) ha (by
    unfold a; rw [← mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ (by positivity)])
  obtain ⟨p,deg,sign⟩ := sign_spec (gate S G A)
  obtain ⟨Q,hc,agree,sectionEq,weighted⟩ := cloud_polynomial C low deg.neg
  obtain ⟨positive,negative⟩ := cloud_signs C ha sign agree
  suffices pins : ∀ x : S → ℝ, (∀ i, a ≤ x i ∧ x i ≤ 1) → ∀ i : S, ∀ M : ℝ, 0 < M →
      (∀ t, a ≤ t → t ≤ 1 → Q (Function.update x i t) ≤ M) →
      Q (Function.update x i a) ≤ M / (4*k) by
    obtain ⟨x,_,ne⟩ := exists_mixed_ne_zero top hk few hc positive pins
    exact ne (weighted.mixed_zero small a x)
  intro x hx i M hM bound
  obtain ⟨q,dq,line⟩ := sectionEq x i
  rw [← line]
  apply pin_estimate hk ha fit hM (dq.trans low.le) (by rw [line]; exact negative x hx i)
  intro t l r; rw [line]
  refine ⟨(positive _ ?_).le,bound t l r⟩
  intro j; by_cases h : j = i
  · subst j; rw [Function.update_self]; exact ⟨l,r⟩
  rw [Function.update_of_ne h]; exact hx _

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
theorem sharp_gate (room : 1024 * Fintype.card G ^ 3 ≤ Fintype.card A) :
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
  let _ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty A := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) room)
  rcases le_total (Fintype.card S) (Fintype.card G) with few | many
  · exact small_lower room few
  obtain ⟨T,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset S))
    (show Fintype.card G ≤ (univ : Finset S).card by simpa using many)
  have count : Fintype.card ↥T = Fintype.card G := (Fintype.card_coe T).trans size
  let _ : Nonempty ↥T := Fintype.card_pos_iff.mp (by omega)
  exact le_trans (by omega) ((small_lower (S:=↥T) room count.le).trans (fewer_slots T))

#check sharp_gate
#print axioms sharp_gate
end
end PartialComposition.Secret.Linear.Slot
