module

public import DenseHCFlatVolume

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {A : Type}

/-- If the test is nonzero on a flat, there is an all-one subflat of relative
codimension at most r. Neither a common certificate nor any uniformity is required. -/
def Certificate (r : ℕ) (test : Cube A → Prop) : Prop :=
  ∀ S : Finset (Cube A), Flat S → (∃ x ∈ S, test x) →
    ∃ T : Finset (Cube A), Flat T ∧ T ⊆ S ∧ S.card ≤ T.card * 2 ^ r ∧ ∀ x ∈ T, test x

namespace Flat

private theorem change_origin (a b c y z : Cube A) :
    tern (tern a y z) (tern b y z) (tern c y z) = tern (tern a b c) y z := by
  funext i
  unfold tern
  cases a i <;> cases b i <;> cases c i <;> cases y i <;> cases z i <;> rfl

private theorem undo (a b c : Cube A) : tern a b (tern a b c) = c := by
  funext i
  unfold tern
  cases a i <;> cases b i <;> cases c i <;> rfl

noncomputable def translate (T : Finset (Cube A)) (y z : Cube A) :=
  T.image fun a => tern a y z

theorem translate_flat {T : Finset (Cube A)} (hf : Flat T) (y z : Cube A) :
    Flat (translate T y z) := by
  intro x hx u hu v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨_, hf _ ha _ hb _ hc, (change_origin _ _ _ _ _).symm⟩

theorem translate_size (T : Finset (Cube A)) (y z : Cube A) :
    (translate T y z).card = T.card := card_image_of_injective _ (tern_inj y z)

/-- Double count (survivor, point in the discarded subflat). A translated copy
is indexed by each point outside T. This avoids choosing coset representatives. -/
theorem split_count {S T B : Finset (Cube A)} (hf : Flat S) (ht : Flat T)
    (ts : T ⊆ S) (bs : B ⊆ S) (bt : Disjoint B T) {y : Cube A} (hy : y ∈ T) :
    B.card * T.card ≤ ∑ z ∈ S \ T, (B ∩ translate T y z).card := by
  rw [← card_product, ← card_sigma]
  let enc : Cube A × Cube A → Σ _ : Cube A, Cube A := fun p => ⟨tern p.2 y p.1, p.1⟩
  apply card_le_card_of_injOn enc
  · intro p hp
    obtain ⟨hb, ha⟩ := mem_product.mp hp
    have h : tern p.2 y p.1 ∉ T := by
      intro hz
      have he := ht _ ha _ hy _ hz
      rw [undo] at he
      exact disjoint_left.mp bt hb he
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hf _ (ts ha) _ (ts hy) _ (bs hb), h⟩,
      mem_inter.mpr ⟨hb, mem_image.mpr ⟨_, ha, undo _ _ _⟩⟩⟩
  · rintro ⟨x,a⟩ _ ⟨w,b⟩ _ he
    have h : x = w := congrArg (fun p : Σ _ : Cube A, Cube A => p.2) he
    subst w
    have eq : tern a y x = tern b y x := congrArg Sigma.fst he
    exact Prod.ext rfl (tern_inj y x eq)

private theorem density_step {s t b q m : ℕ} (ht : 0 < t) (h : s ≤ t * q)
    (hb : b * t * q ^ m ≤ (s - t) * (t * (q - 1) ^ m)) :
    b * q ^ (m + 1) ≤ s * (q - 1) ^ (m + 1) := by
  have he : (s - t) * q ≤ s * (q - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, mul_one]
    exact Nat.sub_le_sub_left h _
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = b * t * q ^ m * q := by rw [pow_succ]; ac_rfl
    _ ≤ (s - t) * (t * (q - 1) ^ m) * q := Nat.mul_le_mul_right _ hb
    _ = (s - t) * q * (t * (q - 1) ^ m) := by ac_rfl
    _ ≤ s * (q - 1) * (t * (q - 1) ^ m) := Nat.mul_le_mul_right _ he
    _ = _ := by rw [pow_succ]; ac_rfl

/-- Each round is charged only while the current flat is too large to be a
flat of survivors. `B` may be any subset of the common zero set. -/
theorem bucket {q cutoff scale : ℕ} (hq : 0 < q)
    (bad : Cube A → Prop)
    (split : ∀ S : Finset (Cube A), Flat S → cutoff < S.card * scale →
      ∃ T : Finset (Cube A), Flat T ∧ T ⊆ S ∧ S.card ≤ T.card * q ∧ ∀ x ∈ T, bad x)
    (m : ℕ) (S B : Finset (Cube A)) (hf : Flat S) (bs : B ⊆ S)
    (clean : ∀ x ∈ B, ¬ bad x) (large : m ≠ 0 → cutoff * q ^ (m - 1) < S.card * scale) :
    B.card * q ^ m ≤ S.card * (q - 1) ^ m := by
  induction m generalizing S B with
  | zero => simpa using card_le_card bs
  | succ m ih =>
    have hlarge : cutoff * q ^ m < S.card * scale := large (Nat.succ_ne_zero _)
    have h : cutoff < S.card * scale := lt_of_le_of_lt
      (Nat.le_mul_of_pos_right cutoff (pow_pos hq m)) hlarge
    obtain ⟨T, ht, ts, hv, hb⟩ := split S hf h
    have tp : 0 < T.card := by
      by_contra! he
      have he' := Nat.eq_zero_of_le_zero he
      rw [he', zero_mul] at hv
      rw [Nat.eq_zero_of_le_zero hv, zero_mul] at h
      omega
    obtain ⟨y, hy⟩ := card_pos.mp tp
    have bt : Disjoint B T := disjoint_left.mpr fun x bx tx => clean x bx (hb x tx)
    apply density_step tp hv
    calc
      _ ≤ (∑ z ∈ S \ T, (B ∩ translate T y z).card) * q ^ m :=
        Nat.mul_le_mul_right _ (split_count hf ht ts bs bt hy)
      _ = ∑ z ∈ S \ T, (B ∩ translate T y z).card * q ^ m := sum_mul _ _ _
      _ ≤ ∑ _z ∈ S \ T, T.card * (q - 1) ^ m := by
        apply sum_le_sum
        intro z _
        rw [← translate_size T y z]
        apply ih _ _ (translate_flat ht y z) inter_subset_right
        · intro x hx
          exact clean _ (mem_inter.mp hx).1
        · intro hm
          rw [translate_size]
          suffices hmul : cutoff * q ^ (m - 1) * q < T.card * scale * q from
            Nat.lt_of_mul_lt_mul_right hmul
          calc
            _ = cutoff * q ^ m := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
            _ < S.card * scale := hlarge
            _ ≤ T.card * q * scale := Nat.mul_le_mul_right _ hv
            _ = _ := by ac_rfl
      _ = _ := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset ts]

end Flat
end DenseHC.Factor
