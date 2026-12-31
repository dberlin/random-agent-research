module

public import DenseHCBucket
public import DenseHCMaskCount

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

/-- No condition at all on factors of collision images. There is also no
assumption that every distinct input has a negative image. -/
structure Projection {w n : ℕ} (r : ℕ) (u : Bool) (F : Data w → DGraph (Fin n)) : Prop where
  legal : ∀ x, Legal u (F x)
  collision : ∀ x, ¬ Distinct x → Hamiltonian (F x)
  cert : ∀ i j, Certificate r (fun x => F x i j)

noncomputable def negatives {w n : ℕ} (α : ℝ) (F : Data w → DGraph (Fin n)) :=
  univ.filter fun x => Distinct x ∧ ¬ Hamiltonian (F x) ∧ HasFactor α (F x)

def Covers {n : ℕ} (α : ℝ) (M : Finset (DGraph (Fin n))) : Prop :=
  ∀ G : DGraph (Fin n), Legal false G → ¬ Hamiltonian G → HasFactor α G →
    ∃ H ∈ M, ¬ Hamiltonian H ∧ Contains H G

namespace Projection
variable {w n r m : ℕ} {u : Bool} {F : Data w → DGraph (Fin n)}

noncomputable def inside (F : Data w → DGraph (Fin n)) (H : DGraph (Fin n)) :=
  univ.filter fun x => Contains H (F x)

private theorem card_data (w : ℕ) : (univ : Finset (Data w)).card = 2 ^ length w := by
  simp [Data, Flat.Lists, Cube, length]

theorem one_mask (hp : Projection r u F) (hw : 6 ≤ w) {H : DGraph (Fin n)}
    (hno : ¬ Hamiltonian H) (hm : r * m ≤ length w / 4) (hr : 1 ≤ r) :
    (inside F H).card * (2 ^ r) ^ m ≤ 2 ^ length w * (2 ^ r - 1) ^ m := by
  let bad := fun x => ¬ Contains H (F x)
  have split : ∀ S : Finset (Data w), Flat S → 2 ^ length w < S.card * 2 ^ (length w / 4) →
      ∃ T : Finset (Data w), Flat T ∧ T ⊆ S ∧ S.card ≤ T.card * 2 ^ r ∧ ∀ x ∈ T, bad x := by
    intro S hs hl
    have ex : ∃ x ∈ S, ¬ Distinct x := by
      by_contra! h
      exact (not_lt_of_ge (Flat.volume hw hs h)) hl
    obtain ⟨x, hx, he⟩ := ex
    have h : ¬ Contains H (F x) := fun hsub => hno (hsub.tour (hp.collision _ he))
    unfold Contains at h
    simp only [not_forall] at h
    obtain ⟨i,j,hij,hmiss⟩ := h
    obtain ⟨T, hT, ht, hsize, hon⟩ := hp.cert i j S hs ⟨x, hx, hij⟩
    exact ⟨T, hT, ht, hsize, fun y hy sub => hmiss (sub i j (hon _ hy))⟩
  rw [← card_data w]
  apply Flat.bucket (by positivity) bad split m _ _ (fun _ _ _ _ _ _ => mem_univ _)
    (subset_univ _) (fun _ hx hn => hn (mem_filter.mp hx).2)
  intro hm'
  rw [card_data, ← pow_mul]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : m - 1 < m) hr) hm

theorem count (hp : Projection r u F) (hw : 6 ≤ w) (hr : 1 ≤ r)
    {α : ℝ} {M : Finset (DGraph (Fin n))} (cover : Covers α M) (hm : r * m ≤ length w / 4) :
    (negatives α F).card * (2 ^ r) ^ m ≤ M.card * (2 ^ length w * (2 ^ r - 1) ^ m) := by
  let T := M.filter fun H => ¬ Hamiltonian H
  have sub : negatives α F ⊆ T.biUnion (inside F) := by
    intro x hx
    obtain ⟨_, _, hn, hd⟩ := mem_filter.mp hx
    obtain ⟨H, hh, hno, hc⟩ := cover (F x) ⟨(hp.legal x).1, by simp⟩ hn hd
    exact mem_biUnion.mpr ⟨H, mem_filter.mpr ⟨hh, hno⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  calc
    _ ≤ (∑ H ∈ T, (inside F H).card) * (2 ^ r) ^ m :=
      Nat.mul_le_mul_right _ (le_trans (card_le_card sub) card_biUnion_le)
    _ = ∑ H ∈ T, (inside F H).card * (2 ^ r) ^ m := sum_mul _ _ _
    _ ≤ ∑ _H ∈ T, 2 ^ length w * (2 ^ r - 1) ^ m :=
      sum_le_sum fun _ hH => hp.one_mask hw (mem_filter.mp hH).2 hm hr
    _ = T.card * (2 ^ length w * (2 ^ r - 1) ^ m) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)

private theorem loss (q : ℕ) (hq : 2 ≤ q) : 2 * (q - 1) ^ q ≤ q ^ q := by
  have bin : ∀ m : ℕ, (q - 1) ^ m * (q - 1 + m) ≤ q ^ m * (q - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h : (q - 1) * (q - 1 + (m + 1)) ≤ (q - 1 + m) * q := by
        have e : q - 1 + 1 = q := by omega
        calc
          _ ≤ (q - 1 + m) * (q - 1 + 1) := by nlinarith
          _ = _ := by rw [e]
      calc
        _ = (q - 1) ^ m * ((q - 1) * (q - 1 + (m + 1))) := by rw [pow_succ, mul_assoc]
        _ ≤ (q - 1) ^ m * ((q - 1 + m) * q) := Nat.mul_le_mul_left _ h
        _ = (q - 1) ^ m * (q - 1 + m) * q := by rw [mul_assoc]
        _ ≤ q ^ m * (q - 1) * q := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ]; ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q - 1)
  calc
    _ = (q - 1) ^ q * (2 * (q - 1)) := by ac_rfl
    _ ≤ (q - 1) ^ q * (q - 1 + q) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := bin q

/-- Finite deficit form. Even one-way reductions must spend linearly many
vertices if the counted negative inputs lose only sublinear entropy. -/
theorem deficit (hp : Projection r u F) (hw : 6 ≤ w) (hr : 1 ≤ r)
    {α : ℝ} {M : Finset (DGraph (Fin n))} (cover : Covers α M) {B d : ℕ}
    (cost : M.card ≤ 2 ^ (B * n)) (many : 2 ^ length w ≤ (negatives α F).card * 2 ^ d) :
    length w < 4 * r * 2 ^ r * (B * n + d + 1) := by
  let q := 2 ^ r
  let t := B * n + d + 1
  have hq : 2 ≤ q := by
    calc
      2 = (2 : ℕ) ^ 1 := by simp
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  by_contra! h
  have hm : r * (q * t) ≤ length w / 4 := by
    change 4 * r * q * t ≤ length w at h
    rw [mul_assoc, mul_assoc] at h
    omega
  have bound := hp.count hw hr cover hm
  have hpq : 0 < (q - 1) ^ (q * t) := pow_pos (by omega) _
  have small : (negatives α F).card * 2 ^ t ≤ 2 ^ (B * n) * 2 ^ length w := by
    apply Nat.le_of_mul_le_mul_right _ hpq
    calc
      _ = (negatives α F).card * (2 * (q - 1) ^ q) ^ t := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ (negatives α F).card * (q ^ q) ^ t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (loss q hq) _)
      _ = (negatives α F).card * q ^ (q * t) := by rw [pow_mul]
      _ ≤ M.card * (2 ^ length w * (q - 1) ^ (q * t)) := bound
      _ ≤ 2 ^ (B * n) * (2 ^ length w * (q - 1) ^ (q * t)) := Nat.mul_le_mul_right _ cost
      _ = _ := by rw [mul_assoc]
  have big : 2 ^ (B * n) * 2 ^ length w * 2 ≤ (negatives α F).card * 2 ^ t := by
    calc
      _ ≤ 2 ^ (B * n) * ((negatives α F).card * 2 ^ d) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ many)
      _ = _ := by unfold t; rw [pow_succ, pow_add]; ac_rfl
  have hpos : 0 < (2 : ℕ) ^ (B * n) * 2 ^ length w := by positivity
  omega

end Projection
end DenseHC.Factor
