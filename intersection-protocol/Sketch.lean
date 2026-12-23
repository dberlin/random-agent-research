import Buckets

/-! Quantized bucket sums modulo 64. A candidate vector compatible with both
the message and Bob's side information is accurate at every coordinate. -/
namespace IntersectionProtocol.Buckets
open Finset
variable {ι : Type*} [DecidableEq ι]

def width (K : ℕ) := 512*K
def rows (K L : ℕ) := width K * (L+1)
abbrev Msg (K L : ℕ) := Fin (rows K L) → Fin (width K) → Fin 64
def bits (K L : ℕ) := 6 * width K * rows K L

theorem alphabet (K L : ℕ) : Fintype.card (Msg K L) = 2^bits K L := by
  simp only [Msg, Fintype.card_fun, Fintype.card_fin, bits, pow_mul]
  norm_num

noncomputable def residue (s : ℝ) : Fin 64 :=
  ⟨(⌊16*s⌋ % 64).toNat, by omega⟩

theorem close (s t z : ℝ) (h : residue s = residue t) (hz : |z| ≤ 1)
    (err : |s-t-z| ≤ 1/32) : |z| < 1/8 := by
  have eq := congrArg Fin.val h
  change (⌊16*s⌋ % 64).toNat = (⌊16*t⌋ % 64).toNat at eq
  obtain ⟨hs, ht⟩ := abs_le.mp hz
  obtain ⟨lo, hi⟩ := abs_le.mp err
  have sl := Int.floor_le (16*s)
  have sh := Int.lt_floor_add_one (16*s)
  have tl := Int.floor_le (16*t)
  have th := Int.lt_floor_add_one (16*t)
  have a : ⌊16*s⌋ < ⌊16*t⌋ + 64 := by exact_mod_cast (show (⌊16*s⌋ : ℝ) < (⌊16*t⌋ : ℝ) + 64 by linarith)
  have b : ⌊16*t⌋ < ⌊16*s⌋ + 64 := by exact_mod_cast (show (⌊16*t⌋ : ℝ) < (⌊16*s⌋ : ℝ) + 64 by linarith)
  have e : ⌊16*s⌋ = ⌊16*t⌋ := by omega
  rw [e] at sl sh
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For each coordinate some row has little interference, even for the
difference of two compatible Alice vectors. No row name needs to be sent. -/
theorem isolate {K L : ℕ} (hk : 0 < K) (I : Finset ι)
    (a : ι → Fin (rows K L) → Fin (width K))
    (ha : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → common (a i) (a j) ≤ 4*(L+1))
    (z : ι → ℝ) (hz : ∑ j ∈ I, |z j| ≤ 2*K) (i : ι) (hi : i ∈ I) :
    ∃ r, |(∑ j ∈ I.filter (fun j => a j r = a i r), z j) - z i| ≤ 1/32 := by
  let E := fun r => ∑ j ∈ I.erase i, if a j r = a i r then |z j| else 0
  have budget : ∑ r, E r ≤ (4*((L : ℝ)+1)) * (2*K) := by
    unfold E
    rw [sum_comm]
    calc _ ≤ ∑ j ∈ I.erase i, 4*((L : ℝ)+1) * |z j| := by
            refine sum_le_sum fun j hj => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact_mod_cast ha j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          (fun _ _ _ => abs_nonneg _)).trans hz) (by positivity)
  have some : ∃ r, E r ≤ 1/32 := by
    by_contra! h
    have hr : 0 < rows K L := by unfold rows width; positivity
    have he : (univ : Finset (Fin (rows K L))).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
    have gt := sum_lt_sum_of_nonempty he
      (f := fun _ => (1/32 : ℝ)) (g := E) (fun r _ => h r)
    have card : (univ : Finset (Fin (rows K L))).card = 512*K*(L+1) :=
      (card_univ.trans (Fintype.card_fin _))
    rw [sum_const, nsmul_eq_mul, card] at gt
    push_cast at gt
    nlinarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_pos (α := ℝ) |>.mpr hk]
  obtain ⟨r, hr⟩ := some
  refine ⟨r, ?_⟩
  rw [sum_filter, ← sum_erase_add _ _ hi, ite_eq_left rfl, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [apply_ite abs, abs_zero, E] using hr

omit [DecidableEq ι] in
def valid (I : Finset ι) (K : ℕ) (x y : ι → ℝ) :=
  (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i ∈ I, |x i - y i| ≤ K

/-- Lemma 13 with a finite one-way message, for an integer budget and any
public upper bound `2^L` on the coordinate count. -/
theorem sketch (I : Finset ι) (K L : ℕ) (hK : 0 < K) (size : I.card ≤ 2^L) :
    ∃ (msg : (ι → ℝ) → Msg K L) (est : Msg K L → (ι → ℝ) → ι → ℝ),
      ∀ x y, valid I K x y → ∀ i ∈ I, |est (msg x) y i - (x i - y i)| < 1/8 := by
  classical
  obtain ⟨a, ha⟩ := code I L (width K) size (by unfold width; positivity)
  let msg := fun (x : ι → ℝ) => (fun r b => residue (∑ j ∈ I.filter (fun j => a j r = b), x j) : Msg K L)
  let pick := fun (m : Msg K L) y => Classical.epsilon fun x => msg x = m ∧ valid I K x y
  refine ⟨msg, fun m y i => pick m y i - y i, ?_⟩
  intro x y hv i hi
  let u := pick (msg x) y
  have hu : msg u = msg x ∧ valid I K u y := Classical.epsilon_spec (p := fun v => msg v = msg x ∧ valid I K v y)
    ⟨x, rfl, hv⟩
  have sum : ∑ j ∈ I, |u j - x j| ≤ 2*K := by
    calc _ ≤ ∑ j ∈ I, (|u j - y j| + |x j - y j|) := by
            refine sum_le_sum fun j _ => ?_
            simpa only [abs_sub_comm (y j) (x j)] using abs_sub_le (u j) (y j) (x j)
      _ ≤ _ := by rw [sum_add_distrib]; linarith [hu.2.2, hv.2]
  obtain ⟨r, hr⟩ := isolate (L := L) hK I a ha (fun j => u j - x j) sum i hi
  rw [sum_sub_distrib] at hr
  have h := close _ _ (u i - x i) (congrFun (congrFun hu.1 r) (a i r)) (by
    obtain ⟨h1,h2⟩ := hu.2.1 i hi
    obtain ⟨h3,h4⟩ := hv.1 i hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩) hr
  simpa only [sub_sub_sub_cancel_right] using h
end IntersectionProtocol.Buckets
