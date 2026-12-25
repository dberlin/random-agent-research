module
public import LinearNoise
public import LinearCharacter
public import LinearSyndrome
public import LinearIteration
public import LinearExtension

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

variable {M T A S : Type} [Fintype M] [Fintype T] [Fintype A] [Fintype S]

private def densityAt (decode : (T → A) → S) (s : S) (x : T → A) : ℝ :=
  if decode x = s then (Fintype.card S : ℝ) else 0

private def plant (c : (T → A) → ℝ) (z : Row T A) : ℝ :=
  ∑ x, uni (T → A) * c x * spread 0 x z

private theorem plant_diff (d : (T → A) → ℝ) (f : Row T A → ℝ) :
    ∑ z, (plant (fun _ => 1) z - plant d z) * f z =
      -(∑ x, (uni (T → A) * (d x - 1)) * ∑ z, spread 0 x z * f z) := by
  simp only [plant, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_neg_distrib]
  rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro z _; ring

private theorem split_eval (d : (T → A) → ℝ) (w : Finset M → T → A → ℝ)
    (c : Finset M → ℝ) (p : ℝ) (f : Row T A → ℝ)
    (h : ∀ x, d x - 1 = ∑ v ∈ (univ : Finset M).powerset.erase ∅, c v * ∏ i, w v i (x i)) :
    ∑ x, (uni (T → A) * (d x - 1)) * ∑ z, spread p x z * f z =
      ∑ v ∈ (univ : Finset M).powerset.erase ∅, c v * charEval (w v) p f := by
  suffices ∀ g : (T → A) → ℝ, ∑ x, (uni (T → A) * (d x - 1)) * g x =
      ∑ v ∈ (univ : Finset M).powerset.erase ∅, c v * ∑ x, (uni (T → A) * ∏ i, w v i (x i)) * g x
    from this (fun x => ∑ z, spread p x z * f z)
  intro g
  simp only [h, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro x _
  ring

private theorem uniform_words [Nonempty A] [DecidableEq S] (decode : (T → A) → S)
    (s : S) (mass : ∑ z, plant (densityAt decode s) z = 1) :
    Fintype.card {x // decode x = s} * Fintype.card S = Fintype.card A ^ Fintype.card T := by
  unfold plant at mass
  rw [sum_comm] at mass
  simp only [spread_zero, ← mul_sum, sum_ite_eq', mem_univ, ite_true, mul_one] at mass
  have val (x) : densityAt decode s x = if decode x = s then (Fintype.card S : ℝ) else 0 := by
    by_cases h : decode x = s <;> simp [densityAt, h]
  unfold uni at mass
  simp_rw [val] at mass
  rw [mul_comm, ← div_eq_mul_inv, div_eq_iff (by positivity), one_mul,
    ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_fun] at mass
  rw [Fintype.card_subtype]
  exact_mod_cast mass

private theorem make_slot [Nonempty A] [DecidableEq S]
    (split : A ≃ Bool × Fin (Fintype.card A / 2)) (label : S ≃ (M → Bool))
    (H : T → M → Bool) (distance : ∀ v : Finset M, v.Nonempty →
      Fintype.card T / 4 ≤ #{i | (∏ j ∈ v, sgn (H i j)) = -1})
    (big : 128 ≤ Fintype.card T) (dv : 8 ∣ Fintype.card T) {t : ℕ}
    (q : Fintype.card A = alphabet t) :
    ∃ D : SlotLaws T A S (3 * (Fintype.card T * 2^t))
      (2^Fintype.card M * (16^(Fintype.card T/8))⁻¹ * Real.exp (36*Fintype.card T/4096)),
      Regular D.decode split (readBits label H) := by
  let decode := fun x : T → A => readBits label H (fun i => (split (x i)).1)
  obtain ⟨w,c,hw,hc,hb,expansion⟩ := encoder_expansion split label H distance
  let d := densityAt decode
  let V := (univ : Finset M).powerset.erase ∅
  have nonempty {v} (hv : v ∈ V) : v.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hv).1
  have moments (s : S) (n : ℕ) (small : n < Fintype.card T / 4) (f : Row T A → ℝ)
      (deg : Deg (ordinary _).coord n f) :
      ∑ z, (plant (fun _ => 1) z - plant (d s) z) * f z = 0 := by
    rw [plant_diff, split_eval (d s) w (c s) 0 f (expansion s)]
    rw [sum_eq_zero, neg_zero]
    intro v hv
    rw [char_low (w v) (hb v (nonempty hv)) small deg, mul_zero]
  have low (s : S) : Vanishes (fun z => plant (fun _ => 1) z - plant (d s) z) (Fintype.card T / 4) := by
    intro n small f deg
    refine Eq.trans ?_ (moments s n small f deg)
    exact sum_congr (by ext; simp) (fun _ _ => rfl)
  have mass (s : S) : ∑ z, plant (d s) z = 1 := by
    have e := moments s 0 (by omega) _ (Deg.const 1)
    have base : ∑ z, plant (fun _ : T → A => 1) z = 1 := by
      unfold plant; rw [sum_comm]; simp only [spread_zero, mul_one, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
      exact uniform
    simp only [mul_one, sum_sub_distrib, base, sub_eq_zero] at e
    exact e.symm
  have pos : 0 < Fintype.card A / 2 := by
    rw [q, alphabet]
    exact Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide)
  have reg : Regular decode split (readBits label H) := by
    refine ⟨fun _ => rfl, fun s => ?_⟩
    rw [Nat.card_eq_fintype_card]
    exact uniform_binary_patterns split (readBits label H) decode (fun _ => rfl) pos
      (fun u => uniform_words decode u (mass u)) s
  refine ⟨⟨decode, fun s => plant (d s), plant (fun _ => 1), ?_, mass, ?_, low, ?_⟩, reg⟩
  · intro s z; apply sum_nonneg; intro x _
    rw [spread_zero]; unfold d densityAt uni; split_ifs <;> positivity
  · intro s z hz
    by_contra! no
    apply hz; apply sum_eq_zero; intro x _
    rw [spread_zero]; by_cases e : decode x = s
    · simp [no x e]
    · simp [d, densityAt, e]
  intro s f deg bounded
  rw [plant_diff, abs_neg]
  refine noise_zero (fun x => uni (T → A) * (d s x - 1)) deg (by positivity) ?_
  intro p hp hu size
  rw [split_eval (d s) w (c s) p f (expansion s)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _v ∈ V, (16^(Fintype.card T/8):ℝ)⁻¹ := by
      apply sum_le_sum; intro v hv; rw [abs_mul, hc, one_mul]
      rw [← q] at size
      exact char_bound (w v) (hw v) (hb v (nonempty hv)) dv hp hu size bounded
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ (by positivity)
      have count : V.card ≤ 2^Fintype.card M := by
        simpa only [card_powerset, card_univ] using card_le_card (erase_subset (∅ : Finset M) (univ.powerset))
      exact_mod_cast count

/-- Local probability laws at the actual scheduled alphabet and cutoff. -/
theorem slot_exists {N : ℕ} (large : 16 ≤ depth N) (t : ℕ) :
    ∃ D : Slot N t, Ready D := by
  obtain ⟨k,big,dv⟩ := group_bound large
  have : Nonempty (Letter t) := Fin.pos_iff_nonempty.mp (by unfold alphabet; positivity)
  have distance := greedyColumns_distance (Equiv.refl (Fin (labels N))) (k:=groups N)
    (by simpa using k) (dvd_trans (by decide : 4 ∣ 8) dv) (by omega)
  have h := make_slot (T:=Group N) (t:=t) (halves t) (signs (labels N))
    (greedyColumns (Equiv.refl _) (groups N)) (by simpa [Group] using distance)
    (by simpa [Group] using big) (by simpa [Group] using dv) (by simp [Letter])
  rw [show Fintype.card (Group N) = groups N from Fintype.card_fin _, Fintype.card_fin (labels N)] at h
  exact h

theorem valid {N : ℕ} (large : 16 ≤ depth N) : Valid N := by
  obtain ⟨_, ready⟩ := slot_exists large 4
  refine ⟨by have := (group_bound large).1; omega, fun s => ?_⟩
  rw [← Nat.card_eq_fintype_card]
  simpa only [Group, Label, Fintype.card_fin] using ready.2 s

/-- The linear degree and list bounds, including both total monotone extensions.
    The size counts all candidates, not just the retained terms. -/
theorem linear_degree {N : ℕ} (large : 16 ≤ depth N) :
    ∃ P : Printed N, P.width ≤ 2^((depth N + 11)*(1 + 4*(depth N+1))) ∧
      P.size ≤ 2^(80 * P.width) ∧ N < 2^68 * bdeg P.family.promise ∧
      Deg (ordinary (Fin N)).coord P.width P.signedList ∧
      (∀ x b, P.family.promise x = some b → P.signedList x = sgn b) ∧
      (∃ d ≤ 3*(1+4*(depth N+1))+1, Circuit (N^2054) d (Outputs P.family)) ∧
      Valid N ∧ Nonempty (Access N (plan N) P) ∧
      ∀ b, Monotone (P.family.colorOr b) ∧
        (∀ x s, P.family.promise x = some s → (P.family.colorOr b x ↔ s = b)) ∧
        ∀ (d : ℕ) (p : Cube (Fin N) → ℝ), Deg (ordinary _).coord d p →
          (∀ x, |p x - (if P.family.colorOr b x then 1 else 0)| ≤ 1/3) →
          N < 2^68 * (3*d) := by
  obtain ⟨_, len, head, lb, chain, total, _⟩ := plan_spec large
  obtain ⟨P,width,size,hard,deg,sign,circuit,index⟩ :=
    certificates large (fun t _ _ => slot_exists large t) len head lb chain total
  refine ⟨P,width,size,hard,deg,sign,circuit,valid large,index,fun b => ⟨P.family.color_mono b,
    fun _ _ h => P.family.color_extends b h,fun d p hp err => ?_⟩⟩
  exact hard.trans_le (Nat.mul_le_mul_left _ (P.family.color_degree b hp err))

#check linear_degree
#print axioms linear_degree
#check slot_exists
#print axioms slot_exists
end
end PartialComposition.Secret.Linear
