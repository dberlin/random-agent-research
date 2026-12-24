module

public import RigidSections

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical Proxy
variable {I J F E : Type} {X : I → Type} [Field F] [Field E] {l : ℕ}

/-- Factors are written on the ambient grid but use only their own block. Values
outside the block's box play no role in a supplied partial decomposition. -/
def LocalFactors (p : Fin l → Pattern I) (a : Fin l → Finset I → (∀ i, X i) → E) : Prop :=
  ∀ j B, B ∈ (p j).parts → ∀ x y, (∀ i ∈ B, x i = y i) → a j B x = a j B y

private theorem interp {V : Type} {S : Finset V} (D : Decoder F S) (y : V → F) (v : V) :
    D.lift y v = ∑ z ∈ S, D.lift (Pi.single z 1) v * y z := by
  have h : D.lift y = D.lift (∑ z ∈ S, y z • Pi.single z 1) := by
    apply D.localize
    intro w hw
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem w hw]
    · simp
    · intro z _ ne; simp [Pi.single_eq_of_ne ne.symm]
  rw [h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

variable {S : ∀ i, Finset (X i)}

/-- Release one axis at a time, applying its interpolation only to the unique
incident block of each term. No division by a factor is required. -/
private theorem release (W : ∀ i, X i → X i → E)
    (sectionW : ∀ i, ∀ v ∈ S i, ∀ z, W i v z = if v = z then 1 else 0)
    (U : (∀ i, X i) → E)
    (fixed : ∀ i x, U x = ∑ z ∈ S i, W i (x i) z * U (Function.update x i z))
    (p : Fin l → Pattern I) (a : Fin l → Finset I → (∀ i, X i) → E)
    (dep : LocalFactors p a)
    (eq : ∀ x, (∀ i, x i ∈ S i) → U x = ∑ j, ∏ B ∈ (p j).parts, a j B x)
    (A : Finset I) :
    ∃ u : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p u ∧
      (∀ x, (∀ i ∉ A, x i ∈ S i) → U x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
      (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ S i) → u j B x = a j B x) ∧
      ∀ i ∈ A, ∀ j, {i} ∈ (p j).parts → ∀ x,
        u j {i} x = ∑ z ∈ S i, W i (x i) z * a j {i} (Function.update x i z) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨a, dep, fun x h => eq x fun i => h i (by simp),
      fun _ _ _ _ _ => rfl, by simp⟩
  | @insert i A _ ih =>
    obtain ⟨u, hu, old, pins, one⟩ := ih
    let w (j : Fin l) (B : Finset I) (x : ∀ i, X i) := if i ∈ B then
      ∑ z ∈ S i, W i (x i) z * u j B (Function.update x i z) else u j B x
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro j B h x y agree
      by_cases hi : i ∈ B
      · simp only [w, ite_eq_left hi, agree i hi]
        apply Finset.sum_congr rfl
        intro z _
        refine congrArg (_ * ·) (hu j B h _ _ ?_)
        intro k hk
        by_cases e : k = i
        · subst k; simp
        · simp only [Function.update_of_ne e, agree k hk]
      · simp only [w, ite_eq_right hi, hu j B h x y agree]
    · intro x hx
      have atRow (z : X i) (hz : z ∈ S i) := old (Function.update x i z) (by
        intro k hk
        by_cases e : k = i
        · subst k; simpa using hz
        · rw [Function.update_of_ne e]; exact hx k (by simp [e, hk]))
      rw [fixed i x, Finset.sum_congr rfl (fun z hz => congrArg (W i (x i) z * ·) (atRow z hz))]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨B, ⟨hb, hi⟩, uniq⟩ := (p j).unique i
      have rest (z : X i) : (∏ C ∈ (p j).parts.erase B, u j C (Function.update x i z)) =
          ∏ C ∈ (p j).parts.erase B, w j C x := by
        apply Finset.prod_congr rfl
        intro C hc
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hc
        have miss : i ∉ C := fun h => ne (uniq C ⟨mem, h⟩)
        rw [show w j C x = u j C x by simp [w, miss]]
        exact hu j C mem _ _ fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
      rw [← Finset.prod_erase_mul _ (fun C => w j C x) hb,
        show w j B x = _ from ite_eq_left hi, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.prod_erase_mul _ _ hb, rest, mul_left_comm]
    · intro j B hb x hx
      by_cases hi : i ∈ B
      · simp only [w, ite_eq_left hi, sectionW i _ (hx i hi), ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq_of_mem _ _ _ (hx i hi), Function.update_eq_self, pins j B hb x hx]
      · simp [w, hi, pins j B hb x hx]
    · intro k hk j hj x
      by_cases e : i = k
      · subst k
        simp only [w, Finset.mem_singleton, ite_true]
        apply Finset.sum_congr rfl
        intro z hz
        refine congrArg (_ * ·) (pins j _ hj _ ?_)
        intro k hk; obtain rfl := Finset.mem_singleton.mp hk; simpa using hz
      · simpa only [w, Finset.mem_singleton, ite_eq_right e] using
          one k ((Finset.mem_insert.mp hk).resolve_left (Ne.symm e)) j hj x

variable [Fintype I] [Fintype J] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- Every short decomposition on the raw box extends, simultaneously over all
extensions and mixtures. The sections determining the singleton factors are
chosen before the field, the list and the decomposition. -/
theorem trace_lift (T : J → (∀ i, X i) → F) (q : ℕ) (hq : 0 < q) :
    ∃ (S : ∀ i, Finset (X i)) (D : ∀ i, Decoder F (S i)),
      (∀ i, (S i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
      ∀ (p : Fin l → Pattern I) (a : Fin l → Finset I → (∀ i, X i) → E), LocalFactors p a →
      (∀ x, (∀ i, x i ∈ S i) → (∑ j, c j * g (T j x)) = ∑ j, ∏ B ∈ (p j).parts, a j B x) →
      ∃ u : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p u ∧
        (∀ x, (∑ j, c j * g (T j x)) = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
        (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ S i) → u j B x = a j B x) ∧
        ∀ j i, {i} ∈ (p j).parts → ∀ x, u j {i} x =
          ∑ z ∈ S i, g ((D i).lift (Pi.single z 1) (x i)) * a j {i} (Function.update x i z) := by
  obtain ⟨S, U, size, agree, sec, same⟩ := rigid_sections T q hq
  choose D fix using sec
  refine ⟨S, D, size, ?_⟩
  intro E _ g c l hl p a dep eq
  let W (i : I) (v z : X i) := g ((D i).lift (Pi.single z 1) v)
  let H (x : ∀ i, X i) := ∑ j, c j * g (U j x)
  have sectionW (i : I) (v : X i) (hv : v ∈ S i) (z : X i) :
      W i v z = if v = z then 1 else 0 := by
    by_cases e : v = z
    · subst v; simp [W, (D i).section_eq _ z hv]
    · simp [W, (D i).section_eq _ v hv, e]
  have fixed (i : I) (x : ∀ i, X i) : H x = ∑ z ∈ S i, W i (x i) z * H (Function.update x i z) := by
    unfold H
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := S i)]
    apply Finset.sum_congr rfl
    intro j _
    have h := interp (D i) (fun v => U j (Function.update x i v)) (x i)
    rw [fix i j x] at h
    rw [h, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [map_mul, mul_left_comm]
  have raw (x) (hx : ∀ i, x i ∈ S i) : H x = ∑ j, ∏ B ∈ (p j).parts, a j B x := by
    simpa only [H, fun j => agree j x hx] using eq x hx
  obtain ⟨u, hu, rep, pins, one⟩ := release W sectionW H fixed p a dep raw Finset.univ
  let x₀ : ∀ i, X i := Classical.arbitrary _
  let f (j : Fin l) (i : I) (v : X i) := u j {i} (Function.update x₀ i v)
  have hf (j : Fin l) (i : I) (hi : {i} ∈ (p j).parts) (x : ∀ i, X i) : u j {i} x = f j i (x i) := by
    apply hu j _ hi
    intro k hk; obtain rfl := Finset.mem_singleton.mp hk; simp
  obtain ⟨b, hb, total, keep, tr⟩ := (same E g c l hl p f a).mpr
    ⟨u, hu, fun x => rep x (by simp), hf, pins⟩
  exact ⟨b, hb, total, tr, fun j i hi x => (keep j i hi x).trans
    ((hf j i hi x).symm.trans (one i (Finset.mem_univ _) j hi x))⟩

#check trace_lift
#print axioms trace_lift
end SliceCore.Block.Rectangular
