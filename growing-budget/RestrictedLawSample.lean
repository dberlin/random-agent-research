import GroupScale
import RestrictedLabels

noncomputable section
namespace GrowingBudget.Restrict
open Finset Real RestrictionEnvelope
open scoped Classical

variable {ι α : Type} [DecidableEq ι] {p : ℝ}

lemma sample_const (p : ℝ) (l : List ι) (a : ℝ) : sample p l (fun _ => a) = a := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [sample,ih]; ring

lemma sample_add (p : ℝ) (l : List ι) (f g : Finset ι → ℝ) :
    sample p l (fun F => f F + g F) = sample p l f + sample p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons j l ih =>
    simp only [sample,ih f g,
      ih (fun F => f (insert j F)) (fun F => g (insert j F))]; ring

lemma sample_sub (p : ℝ) (l : List ι) (f g : Finset ι → ℝ) :
    sample p l (fun F => f F - g F) = sample p l f - sample p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons j l ih =>
    simp only [sample,ih f g,
      ih (fun F => f (insert j F)) (fun F => g (insert j F))]; ring

lemma sample_mul (p : ℝ) (l : List ι) (a : ℝ) (f : Finset ι → ℝ) :
    sample p l (fun F => a * f F) = a * sample p l f := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [sample,ih f,ih (fun F => f (insert j F))]; ring

lemma sample_div (p : ℝ) (l : List ι) (f : Finset ι → ℝ) (a : ℝ) :
    sample p l (fun F => f F / a) = sample p l f / a := by
  simp only [div_eq_inv_mul, sample_mul]

lemma sample_sum (p : ℝ) (l : List ι) (S : Finset α) (f : Finset ι → α → ℝ) :
    sample p l (fun F => ∑ i ∈ S, f F i) = ∑ i ∈ S, sample p l (fun F => f F i) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    rw [sample, ih f, ih (fun F => f (insert j F)),mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => rfl

lemma sample_mono (hp : 0 ≤ p) (hq : p ≤ 1) (l : List ι) {f g : Finset ι → ℝ}
    (h : ∀ F, (∀ i ∈ F, i ∈ l) → f F ≤ g F) : sample p l f ≤ sample p l g := by
  induction l generalizing f g with
  | nil => exact h ∅ (by simp)
  | cons j l ih =>
    rw [sample,sample]
    apply add_le_add (mul_le_mul_of_nonneg_left (ih (fun F hf => h F fun i hi =>
      List.mem_cons_of_mem _ (hf i hi))) (sub_nonneg.mpr hq))
    apply mul_le_mul_of_nonneg_left _ hp
    apply ih
    exact fun F hf => h (insert j F) fun i hi => List.mem_cons.mpr ((mem_insert.mp hi).imp_right (hf i))

lemma sample_congr (hp : 0 ≤ p) (hq : p ≤ 1) (l : List ι) {f g : Finset ι → ℝ}
    (h : ∀ F, (∀ i ∈ F, i ∈ l) → f F = g F) : sample p l f = sample p l g :=
  le_antisymm (sample_mono hp hq l fun F hf => (h F hf).le)
    (sample_mono hp hq l fun F hf => (h F hf).ge)

lemma exists_sample_lt (hp : 0 ≤ p) (hq : p ≤ 1) {l : List ι} {f : Finset ι → ℝ}
    {c : ℝ} (h : sample p l f < c) : ∃ F, f F < c := by
  by_contra! hn
  exact h.not_ge ((sample_const p l c).ge.trans (sample_mono hp hq l fun F _ => hn F))

/-- The exact variance of the number of retained positions in `A`.
Only distinct list entries are counted, with one independent erasure per bit. -/
lemma mask_variance (hp : 0 ≤ p) (hq : p ≤ 1) (l : List ι) (hl : l.Nodup) (A : Finset ι) :
    sample p l (fun F => (((F ∩ A).card:ℝ) - p*(l.toFinset ∩ A).card)^2) =
      p*(1-p)*(l.toFinset ∩ A).card := by
  induction l with
  | nil => simp [sample]
  | cons j l ih =>
    obtain ⟨hj,hu⟩ := List.nodup_cons.mp hl
    let v (F : Finset ι) := (((F ∩ A).card:ℝ) - p*(l.toFinset ∩ A).card)
    let n := (((insert j l.toFinset ∩ A).card:ℝ))
    let f (F : Finset ι) := (((F ∩ A).card:ℝ) - p*n)^2
    rw [sample,List.toFinset_cons]
    change (1-p) * sample p l f + p * sample p l (fun F => f (insert j F)) = p*(1-p)*n
    rw [← sample_mul,← sample_mul,← sample_add]
    by_cases h : j ∈ A
    · have len (F : Finset ι) (hf : j ∉ F) :
          ((insert j F ∩ A).card:ℝ) = (F ∩ A).card + (1:ℝ) := by
        have eq : insert j F ∩ A = insert j (F ∩ A) := by
          ext i; by_cases hi : i = j <;> simp [hi,h]
        rw [eq,card_insert_of_notMem (by simp [hf])]; push_cast; rfl
      have he : n = ((l.toFinset ∩ A).card:ℝ)+1 := len _ (by simpa)
      have val : ∀ F : Finset ι, (∀ i ∈ F, i ∈ l) →
          (1-p)*f F + p*f (insert j F) = v F ^ 2 + p*(1-p) := by
        intro F hF
        unfold f v
        rw [len F (fun he => hj (hF j he)),he]; ring
      rw [sample_congr hp hq l val,sample_add,sample_const,he]
      unfold v; rw [ih hu]; ring
    · have he (F : Finset ι) : insert j F ∩ A = F ∩ A := by
        ext i; by_cases hi : i = j <;> simp [hi,h]
      have val : ∀ F : Finset ι, (∀ i ∈ F, i ∈ l) →
          (1-p)*f F + p*f (insert j F) = v F ^ 2 := by
        intro F _
        unfold f v n; rw [he,he]; ring
      rw [sample_congr hp hq l val]
      unfold v n; rw [he,ih hu]

variable [Fintype ι]

lemma variance_bound (hp : 0 ≤ p) (hq : p ≤ 1) (A : Finset ι) :
    sample p univ.toList (fun F => (((F ∩ A).card:ℝ) - p*A.card)^2) ≤ p*A.card := by
  have h := mask_variance hp hq univ.toList (nodup_toList _) A
  simp only [toList_toFinset,univ_inter] at h
  rw [h]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma width_tail (hp : 0 ≤ p) (hq : p ≤ 1) (A : Finset ι) {a : ℝ}
    (ha : 0 < a) (h : p*A.card ≤ 2*a) :
    sample p univ.toList (fun F => if (F ∩ A).card ≤ ⌊4*a⌋₊ then 0 else 1) ≤ 1/a := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*a^2 by positivity)
  rw [← sample_mul]
  have pt (F : Finset ι) : 4*a^2 * (if (F ∩ A).card ≤ ⌊4*a⌋₊ then (0:ℝ) else 1) ≤
      (((F ∩ A).card:ℝ) - p*A.card)^2 := by
    split
    · simp [sq_nonneg]
    · rename_i he
      have he' := lt_of_not_ge (mt Nat.le_floor he)
      rw [mul_one,show 4*a^2 = (2*a)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
  apply (sample_mono hp hq _ fun F _ => pt F).trans
  refine ((variance_bound hp hq A).trans h).trans ?_
  field_simp; linarith

#print axioms mask_variance
#print axioms width_tail
end GrowingBudget.Restrict
