module

public import DenseHCFlat

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

def length (w : ℕ) := 2 ^ w * (2 * w)

abbrev Data (w : ℕ) := Flat.Lists (Fin (2 ^ w)) (Fin (2 * w))

namespace Flat

/-- Projecting away a row and counting the largest possible relative fiber at
that stage. Coordinates outside the live set are represented by zero rows. -/
theorem factorial_bound {I B : Type} [Fintype B] (J : Finset I) (S : Finset (Lists I B))
    (hf : Flat S) (hs : Separate J S)
    (hz : ∀ x ∈ S, ∀ i ∉ J, row x i = fun _ => false) :
    S.card * J.card.factorial ≤ 2 ^ (J.card * Fintype.card B) := by
  induction J using Finset.strongInductionOn generalizing S with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|hj
    · have h : S.card ≤ 1 := card_le_one.mpr (by
        intro x hx y hy
        funext ⟨i,b⟩
        exact congrFun ((hz _ hx i (notMem_empty _)).trans (hz _ hy i (notMem_empty _)).symm) b)
      simpa using h
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    obtain ⟨i, hi, hw⟩ := small_row hf hs hx hj
    let T := S.image (clear i)
    have ht : Separate (J.erase i) T := by
      intro y hy a ha b hb h
      obtain ⟨z, hz', rfl⟩ := mem_image.mp hy
      obtain ⟨na, ma⟩ := mem_erase.mp ha
      obtain ⟨nb, mb⟩ := mem_erase.mp hb
      apply hs _ hz' ma mb
      simpa only [clear, put_other _ na, put_other _ nb] using h
    have hu : ∀ y ∈ T, ∀ j ∉ J.erase i, row y j = fun _ => false := by
      intro y hy j hj'
      obtain ⟨z, hz', rfl⟩ := mem_image.mp hy
      by_cases he : j = i
      · subst j; exact put_self _ _ _
      · rw [clear, put_other _ he]
        exact hz _ hz' j (fun h => hj' (mem_erase.mpr ⟨he, h⟩))
    have recBound := ih (J.erase i) (erase_ssubset hi) T (clear_flat hf i) ht hu
    have e := card_erase_add_one hi
    have fac : J.card.factorial = J.card * (J.erase i).card.factorial := by
      simpa only [e] using Nat.factorial_succ (J.erase i).card
    calc
      _ ≤ (T.card * (ways S x i).card) * J.card.factorial :=
        Nat.mul_le_mul_right _ (clear_card hf hx i)
      _ = T.card * (J.erase i).card.factorial * ((ways S x i).card * J.card) := by
        rw [fac]; ac_rfl
      _ ≤ 2 ^ ((J.erase i).card * Fintype.card B) * 2 ^ Fintype.card B :=
        Nat.mul_le_mul recBound hw
      _ = _ := by rw [← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, e]

private theorem factorial_tail (t m : ℕ) : t ^ m ≤ (t + m).factorial := by
  induction m with
  | zero => rw [pow_zero]; exact Nat.factorial_pos _
  | succ m ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- A quarter of the bit length suffices; retain the sharper factorial bound
above to avoid rounding a logarithm per row. -/
theorem volume {w : ℕ} (hw : 6 ≤ w) {S : Finset (Data w)} (hf : Flat S)
    (hs : ∀ x ∈ S, Distinct x) : S.card * 2 ^ (length w / 4) ≤ 2 ^ length w := by
  have hsep : Separate univ S := fun x hx => (hs x hx).injOn
  have h := factorial_bound univ S hf hsep (fun _ _ _ hi => (hi (mem_univ _)).elim)
  simp only [card_univ, Fintype.card_fin] at h
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  let t := 2 ^ (w - 2)
  have eq : 2 ^ w = t + 3 * t := by
    calc
      (2 : ℕ) ^ w = 2 ^ (w - 2 + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ w)]
      _ = t + 3 * t := by rw [pow_add]; unfold t; omega
  rw [eq]
  apply le_trans _ (factorial_tail t (3 * t))
  unfold t
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold length
  rw [eq]
  change (t + 3 * t) * (2 * w) / 4 ≤ (w - 2) * (3 * t)
  have h1 : 2 * w ≤ (w - 2) * 3 := by omega
  have h2 := Nat.mul_le_mul_right t h1
  have h3 : (t + 3 * t) * (2 * w) ≤ 4 * ((w - 2) * (3 * t)) := by
    calc
      _ = 4 * (2 * w * t) := by ring
      _ ≤ 4 * ((w - 2) * 3 * t) := Nat.mul_le_mul_left _ h2
      _ = _ := by rw [Nat.mul_assoc (w - 2)]
  omega

end Flat
end DenseHC.Factor
