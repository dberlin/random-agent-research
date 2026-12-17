import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent erasures. The proof uses two coupled Bernoulli rates, not differentiation. -/
namespace RestrictionEnvelope
open Finset
variable {ι : Type} [DecidableEq ι]

/-- Expected payoff when every coordinate of the list is independently retained with rate p. -/
def sample (p : ℝ) : List ι → (Finset ι → ℝ) → ℝ
  | [], g => g ∅
  | j :: l, g => (1-p) * sample p l g + p * sample p l (fun s => g (insert j s))

/-- Sum of the losses from removing one live coordinate at a time. -/
def marginalSum (g : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ j ∈ s, (g s - g (s.erase j))

def IncreasingGains (g : Finset ι → ℝ) : Prop :=
  ∀ s t j, s ⊆ t → j ∉ t → g (insert j s) - g s ≤ g (insert j t) - g t

private theorem fix_bit {g : Finset ι → ℝ} (hg : IncreasingGains g) (j : ι) :
    IncreasingGains (fun s => g (insert j s)) := by
  intro s t k h hk
  by_cases e : j = k
  · subst k; simp
  simpa only [Finset.insert_comm k j] using
    hg (insert j s) (insert j t) k (insert_subset_insert j h) (by simp [hk, Ne.symm e])

private theorem sample_sub (l : List ι) (p : ℝ) (g h : Finset ι → ℝ) :
    sample p l (fun s => g s - h s) = sample p l g - sample p l h := by
  induction l generalizing g h with
  | nil => rfl
  | cons j l ih =>
    simp only [sample, ih g h, ih (fun s => g (insert j s)) (fun s => h (insert j s))]
    ring

private theorem sample_congr (l : List ι) (p : ℝ) (g h : Finset ι → ℝ)
    (same : ∀ s, (∀ j ∈ s, j ∈ l) → g s = h s) : sample p l g = sample p l h := by
  induction l generalizing g h with
  | nil => exact same ∅ (by simp)
  | cons j l ih =>
    rw [sample, sample, ih g h (fun s hs => same s fun k hk => List.mem_cons_of_mem _ (hs k hk))]
    congr 1
    apply congrArg (fun z => p * z)
    apply ih
    intro s hs
    apply same
    intro k hk
    rcases mem_insert.mp hk with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs k hm)

/-- Monotone coupling: the head is absent in both samples, present only in
    the second, or present in both, with masses 1-q, q-p, and p. -/
private theorem couple {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (l : List ι) (g h : Finset ι → ℝ)
    (hgh : ∀ s t, s ⊆ t → (∀ j ∈ t, j ∈ l) → g s ≤ h t) :
    sample p l g ≤ sample q l h := by
  induction l generalizing g h with
  | nil => exact hgh ∅ ∅ (Subset.refl _) (by simp)
  | cons j l ih =>
    have sub : ∀ t : Finset ι, (∀ k ∈ t, k ∈ l) → ∀ k ∈ insert j t, k ∈ j :: l := by
      intro t ht k hk
      rw [List.mem_cons]
      exact (mem_insert.mp hk).imp_right (ht k)
    have a := ih g h (fun s t st ht => hgh s t st (fun k hk => List.mem_cons_of_mem _ (ht k hk)))
    have b := ih g (fun s => h (insert j s)) fun s t st ht =>
      hgh _ _ (st.trans (subset_insert _ _)) (sub t ht)
    have c := ih (fun s => g (insert j s)) (fun s => h (insert j s)) fun s t st ht =>
      hgh _ _ (insert_subset_insert j st) (sub t ht)
    rw [sample, sample]
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hpq), mul_le_mul_of_nonneg_left c hp]

private theorem sample_bounds {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (l : List ι) (g : Finset ι → ℝ) (c : ℝ) (hg : ∀ s, g s ≤ c + s.card) :
    sample p l g ≤ c + p * l.length := by
  induction l generalizing g c with
  | nil => simpa [sample] using hg ∅
  | cons j l ih =>
    have a := ih g c hg
    have b := ih (fun s => g (insert j s)) (c+1) (by
      intro s
      have v : ((insert j s).card : ℝ) ≤ (s.card : ℝ) + 1 := by
        exact_mod_cast card_insert_le j s
      linarith [hg (insert j s)])
    simp only [sample, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hq), mul_le_mul_of_nonneg_left b hp]

private theorem sum_cons (p : ℝ) (j : ι) (l : List ι) (hj : j ∉ l) (g : Finset ι → ℝ) :
    sample p (j :: l) (marginalSum g) =
      (1-p) * sample p l (marginalSum g) + p *
      (sample p l (fun s => g (insert j s)) - sample p l g +
       sample p l (marginalSum (fun s => g (insert j s)))) := by
  let f := fun s : Finset ι => g (insert j s)
  have h : sample p l (fun s => marginalSum g (insert j s)) =
      sample p l f - sample p l g + sample p l (marginalSum f) := by
    rw [show sample p l f - sample p l g + sample p l (marginalSum f) =
      sample p l f - (sample p l g - sample p l (marginalSum f)) by ring,
      ← sample_sub, ← sample_sub]
    apply sample_congr
    intro s hs
    have hj' : j ∉ s := fun h => hj (hs j h)
    unfold marginalSum
    rw [sum_insert hj', erase_insert hj', sub_sub_eq_add_sub, add_sub_right_comm]
    congr 1
    apply sum_congr rfl
    intro k hk
    have ne : k ≠ j := by rintro rfl; contradiction
    simp [f, erase_insert_of_ne ne.symm]
  rw [sample, h]

private theorem sample_zero (l : List ι) (g : Finset ι → ℝ) : sample 0 l g = g ∅ := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [sample, ih]

/-- A finite secant inequality with both endpoints. Increasing gains are the
    only hypothesis on the payoff; the empty mask need not have value zero. -/
theorem mask_secant {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1)
    (l : List ι) (hl : l.Nodup) (g : Finset ι → ℝ) (hg : IncreasingGains g) :
    sample p l g - g ∅ ≤ sample p l (marginalSum g) ∧
    sample p l (marginalSum g) ≤ sample (2*p) l g - sample p l g := by
  induction l generalizing g with
  | nil => simp [sample, marginalSum]
  | cons j l ih =>
    obtain ⟨hj,hl'⟩ := List.nodup_cons.mp hl
    let f := fun s : Finset ι => g (insert j s)
    let gain := fun s : Finset ι => f s - g s
    have mono : ∀ s t, s ⊆ t → (∀ k ∈ t, k ∈ l) → gain s ≤ gain t :=
      fun s t st ht => hg s t j st (fun h => hj (ht j h))
    have slope := couple hp (show p ≤ 2*p by linarith) hq l gain gain mono
    have first := couple le_rfl hp (show p ≤ 1 by linarith) l gain gain mono
    rw [sample_zero] at first
    unfold gain at first slope
    rw [sample_sub] at first
    rw [sample_sub, sample_sub] at slope
    obtain ⟨a,b⟩ := ih hl' g hg
    obtain ⟨c,d⟩ := ih hl' f (fix_bit hg j)
    rw [sum_cons p j l hj]
    simp only [sample]
    have hn : 0 ≤ 1-p := by linarith
    constructor
    · linarith only [mul_le_mul_of_nonneg_left a hn, mul_le_mul_of_nonneg_left c hp,
        mul_le_mul_of_nonneg_left first hp]
    · linarith only [mul_le_mul_of_nonneg_left b hn, mul_le_mul_of_nonneg_left d hp,
        mul_le_mul_of_nonneg_left slope hp]

variable [Fintype ι]

noncomputable def fraction (g : Finset ι → ℝ) (p : ℝ) :=
  sample p univ.toList g / (p * Fintype.card ι)

noncomputable def correlation (g : Finset ι → ℝ) (p : ℝ) :=
  (sample p univ.toList (marginalSum g) - sample p univ.toList g) / (p * Fintype.card ι)

theorem fraction_cap {g : Finset ι → ℝ} (h : ∀ s, g s ≤ s.card)
    {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) [Nonempty ι] : fraction g p ≤ 1 := by
  have pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (mul_pos hp pos)).mpr
  simpa using sample_bounds hp.le hq univ.toList g 0 (by simpa using h)

theorem correlation_bounds {g : Finset ι → ℝ} (empty : g ∅ = 0) (hg : IncreasingGains g)
    {p : ℝ} (hp : 0 < p) (hq : 2*p ≤ 1) [Nonempty ι] :
    0 ≤ correlation g p ∧ correlation g p ≤ 2 * (fraction g (2*p) - fraction g p) := by
  have pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨a,b⟩ := mask_secant hp.le hq univ.toList univ.nodup_toList g hg
  rw [empty, sub_zero] at a
  unfold correlation fraction
  constructor
  · exact div_nonneg (sub_nonneg.mpr a) (mul_pos hp pos).le
  · rw [mul_assoc 2 p, mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),
        ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hp pos).le

#print axioms mask_secant
#print axioms correlation_bounds
end RestrictionEnvelope
