import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite simultaneous isolation by a single tuple of tests. The probabilistic
argument is a count of tuples with replacement. For integer differences we
use Mersenne residues, with a collision estimate proved from scratch. -/
namespace CellShift
open Finset

variable {I W : Finset ℕ} {t M J L n : ℕ}

def samples (K : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | t+1 => (K ×ˢ samples K t).image (fun z => z.1 :: z.2)

theorem card_samples (K : Finset ℕ) (t : ℕ) : (samples K t).card = K.card^t := by
  induction t with
  | zero => simp [samples]
  | succ t ih =>
    rw [samples, card_image_of_injective, card_product, ih, pow_succ']
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2

theorem mem_samples {K : Finset ℕ} {u : List ℕ} :
    u ∈ samples K t ↔ u.length = t ∧ ∀ k ∈ u, k ∈ K := by
  induction t generalizing u with
  | zero => cases u <;> simp [samples]
  | succ t ih => cases u <;> simp [samples, ih, and_assoc, and_left_comm, and_comm]

/-- A bad event allowed at most J seeds for each word spoils strictly
more than half the words for at most 2J seeds. No equality of the word-set
sizes for different shifts is required. -/
theorem few_poor {α : Type} [DecidableEq α] (Ω : Finset α) (bad : ℕ → Finset α)
    (bound : ∀ w ∈ W, (bad w).card ≤ J) :
    (Ω.filter fun u => W.card < 2 * (W.filter fun w => u ∈ bad w).card).card ≤ 2*J := by
  let count (u : α) := (W.filter fun w => u ∈ bad w).card
  let poor := Ω.filter fun u => W.card < 2 * count u
  obtain h | h := W.eq_empty_or_nonempty
  · subst W; simp
  have inc : (∑ u ∈ Ω, count u) ≤ W.card * J := by
    have e (u : α) : count u = ∑ w ∈ W, if u ∈ bad w then (1 : ℕ) else 0 := by
      rw [sum_boole,Nat.cast_id]
    simp_rw [e]
    rw [sum_comm]
    have each (w : ℕ) (hw : w ∈ W) : (∑ u ∈ Ω, if u ∈ bad w then (1 : ℕ) else 0) ≤ J := by
      rw [sum_boole,Nat.cast_id]
      exact (card_le_card (show Ω.filter (· ∈ bad w) ⊆ bad w from
        fun _ hu => (mem_filter.mp hu).2)).trans (bound w hw)
    simpa using sum_le_sum each
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr h)
  calc W.card * poor.card = ∑ _u ∈ poor, W.card := by simp [mul_comm]
       _ ≤ ∑ u ∈ poor, 2 * count u := sum_le_sum fun _ hu => (mem_filter.mp hu).2.le
       _ ≤ ∑ u ∈ Ω, 2 * count u := sum_le_sum_of_subset (filter_subset _ _)
       _ = 2 * ∑ u ∈ Ω, count u := (mul_sum ..).symm
       _ ≤ 2 * (W.card * J) := Nat.mul_le_mul_left 2 inc
       _ = W.card * (2 * J) := by ring

/-- For each shift and supported word, candidates include a designated
answer and at most M rivals. A single tuple isolates the designated answer
on at least half the words of *every* shift. -/
theorem isolate {α β : Type} [DecidableEq α] [DecidableEq β]
    (I K : Finset ℕ) (W : ℕ → Finset ℕ) (R : ℕ → ℕ → Finset α)
    (goal : ℕ → ℕ → α) (test : ℕ → α → β)
    (size : ∀ s ∈ I, ∀ w ∈ W s, (R s w).card ≤ M)
    (hit : ∀ s ∈ I, ∀ w ∈ W s, goal s w ∈ R s w)
    (collision : ∀ s ∈ I, ∀ w ∈ W s, ∀ x ∈ R s w, x ≠ goal s w →
      (K.filter fun k => test k x = test k (goal s w)).card ≤ J)
    (amplify : I.card * (2 * (M * J^t)) < K.card^t) :
    ∃ u ∈ samples K t, ∀ s ∈ I, ∃ V ⊆ W s, (W s).card ≤ 2 * V.card ∧
      ∀ w ∈ V, ∀ x, (x ∈ R s w ∧ ∀ k ∈ u, test k x = test k (goal s w)) ↔ x = goal s w := by
  let Ω := samples K t
  let fail (s w : ℕ) (x : α) := K.filter (fun k => test k x = test k (goal s w))
  let bad (s w : ℕ) := ((R s w).erase (goal s w)).biUnion fun x => samples (fail s w x) t
  let poor (s : ℕ) := Ω.filter fun u => (W s).card < 2 * ((W s).filter fun w => u ∈ bad s w).card
  have bound (s : ℕ) (hs : s ∈ I) (w : ℕ) (hw : w ∈ W s) :
      (bad s w).card ≤ M * J^t := by
    apply card_biUnion_le.trans
    have each (x : α) (hx : x ∈ (R s w).erase (goal s w)) :
        (samples (fail s w x) t).card ≤ J^t := by
      rw [card_samples]
      exact Nat.pow_le_pow_left (collision s hs w hw x (mem_erase.mp hx).2 (mem_erase.mp hx).1) t
    apply (sum_le_sum each).trans
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ (card_erase_le.trans (size s hs w hw))
  have few (s : ℕ) (hs : s ∈ I) : (poor s).card ≤ 2 * (M * J^t) :=
    few_poor Ω (bad s) (bound s hs)
  have small : (I.biUnion poor).card < Ω.card := by
    apply card_biUnion_le.trans_lt
    apply (sum_le_sum few).trans_lt
    simpa [Ω, card_samples] using amplify
  obtain ⟨u,hu,clean⟩ : ∃ u ∈ Ω, u ∉ I.biUnion poor := by
    by_contra! all
    exact small.not_ge (card_le_card all)
  refine ⟨u,hu,?_⟩
  intro s hs
  have half : 2 * ((W s).filter fun w => u ∈ bad s w).card ≤ (W s).card := by
    by_contra! h
    exact clean (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hu,h⟩⟩)
  refine ⟨(W s).filter (fun w => u ∉ bad s w), filter_subset _ _, ?_, ?_⟩
  · have := card_filter_add_card_filter_not (s := W s) (fun w => u ∈ bad s w)
    omega
  intro w hw x
  obtain ⟨hw',good⟩ := mem_filter.mp hw
  constructor
  · rintro ⟨hx,he⟩
    by_contra ne
    refine good (mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨ne,hx⟩,mem_samples.mpr ?_⟩)
    have hh := mem_samples.mp hu
    exact ⟨hh.1,fun k hk => mem_filter.mpr ⟨hh.2 k hk,he k hk⟩⟩
  · rintro rfl
    exact ⟨hit s hs w hw', fun _ _ => rfl⟩

/-- A code of minimum distance δ on the actual candidate sets suffices;
the tuple is independent of the shift and of the chosen candidate. -/
theorem isolate_code {α : Type} [DecidableEq α] {δ : ℕ}
    (I : Finset ℕ) (W : ℕ → Finset ℕ) (R : ℕ → ℕ → Finset α)
    (goal : ℕ → ℕ → α) (code : α → ℕ → Bool)
    (size : ∀ s ∈ I, ∀ w ∈ W s, (R s w).card ≤ M)
    (hit : ∀ s ∈ I, ∀ w ∈ W s, goal s w ∈ R s w)
    (dist : ∀ s ∈ I, ∀ w ∈ W s, ∀ x ∈ R s w, ∀ y ∈ R s w, x ≠ y →
      δ ≤ ((range n).filter fun k => code x k ≠ code y k).card)
    (amplify : I.card * (2 * (M * (n-δ)^t)) < n^t) :
    ∃ u ∈ samples (range n) t, ∀ s ∈ I, ∃ V ⊆ W s, (W s).card ≤ 2 * V.card ∧
      ∀ w ∈ V, ∀ x, (x ∈ R s w ∧ ∀ k ∈ u, code x k = code (goal s w) k) ↔ x = goal s w := by
  apply isolate (M := M) (J := n-δ) I (range n) W R goal (fun k x => code x k) size hit
  · intro s hs w hw x hx ne
    have d := dist s hs w hw x hx _ (hit s hs w hw) ne
    have h := card_filter_add_card_filter_not (s := range n) (fun k => code x k = code (goal s w) k)
    rw [card_range] at h
    change δ ≤ ((range n).filter fun k => ¬code x k = code (goal s w) k).card at d
    omega
  · simpa using amplify

def modulus (k : ℕ) := 2^k - 1

private theorem power_one_of_sub {p a b : ℕ} (hle : a ≤ b)
    (ha : 2^a ≡ 1 [MOD p]) (hb : 2^b ≡ 1 [MOD p]) : 2^(b-a) ≡ 1 [MOD p] := by
  have h := (Nat.ModEq.refl (2^(b-a))).mul ha
  rw [← pow_add, Nat.sub_add_cancel hle, mul_one] at h
  exact h.symm.trans hb

private theorem power_one {p a b : ℕ} (co : a.Coprime b)
    (ha : 2^a ≡ 1 [MOD p]) (hb : 2^b ≡ 1 [MOD p]) : 2 ≡ 1 [MOD p] := by
  by_cases h : a = 0
  · subst a; rw [Nat.coprime_zero_left] at co; simpa [co] using hb
  by_cases g : b = 0
  · subst b; rw [Nat.coprime_zero_right] at co; simpa [co] using ha
  rcases le_total a b with le | le
  · exact power_one ((Nat.coprime_sub_self_right le).mpr co) ha (power_one_of_sub le ha hb)
  · exact power_one ((Nat.coprime_sub_self_left le).mpr co) (power_one_of_sub le hb ha) hb
termination_by a+b
decreasing_by all_goals omega

theorem coprime_modulus {a b : ℕ} (co : a.Coprime b) : (modulus a).Coprime (modulus b) := by
  apply Nat.coprime_of_dvd'
  intro p _ ha hb
  have h (k : ℕ) (hk : p ∣ modulus k) : 2^k ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (show 1 ≤ 2^k by exact Nat.pow_pos (by decide))).mpr hk).symm
  exact (Nat.modEq_iff_dvd' (show 1 ≤ 2 by decide)).mp (power_one co (h a ha) (h b hb)).symm

private theorem dvd_product (T : Finset ℕ) {z : ℕ}
    (prime : ∀ k ∈ T, k.Prime) (div : ∀ k ∈ T, modulus k ∣ z) : (∏ k ∈ T, modulus k) ∣ z := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hk ih =>
    rw [prod_insert hk]
    have co (j : ℕ) (hj : j ∈ T) : (modulus k).Coprime (modulus j) :=
      coprime_modulus ((Nat.coprime_primes (prime k (mem_insert_self _ _))
        (prime j (mem_insert_of_mem hj))).mpr (by rintro rfl; contradiction))
    have all (U : Finset ℕ) (hu : U ⊆ T) : (modulus k).Coprime (∏ j ∈ U, modulus j) := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert j U hj hi =>
        rw [prod_insert hj]
        exact (co j (hu (mem_insert_self _ _))).mul_right (hi (fun i h => hu (mem_insert_of_mem h)))
    exact (all T (fun _ h => h)).mul_dvd_of_dvd_of_dvd (div _ (mem_insert_self _ _))
      (ih (fun _ h => prime _ (mem_insert_of_mem h)) (fun _ h => div _ (mem_insert_of_mem h)))

/-- A nonzero error of less than n bits can be divisible by at most n/L
of the Mersenne moduli whose distinct prime exponents exceed L. -/
theorem residue_collisions (K : Finset ℕ) (hl : 0 < L)
    (prime : ∀ k ∈ K, k.Prime) (large : ∀ k ∈ K, L < k)
    {x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (ne : x ≠ y) :
    (K.filter fun k => x % modulus k = y % modulus k).card ≤ n / L := by
  let T := K.filter fun k => x % modulus k = y % modulus k
  let z := max x y - min x y
  have zp : 0 < z := by unfold z; omega
  have zu : z < 2^n := by unfold z; omega
  have div (k : ℕ) (hk : k ∈ T) : modulus k ∣ z := by
    have he : x ≡ y [MOD modulus k] := (mem_filter.mp hk).2
    rcases le_total x y with h | h
    · simpa only [z, max_eq_right h, min_eq_left h] using (Nat.modEq_iff_dvd' h).mp he
    · simpa only [z, max_eq_left h, min_eq_right h] using (Nat.modEq_iff_dvd' h).mp he.symm
  have low (k : ℕ) (hk : k ∈ T) : 2^L ≤ modulus k := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+1 ≤ k from large k (mem_filter.mp hk).1)
    rw [pow_succ] at hh
    have pos : 0 < 2^L := by positivity
    unfold modulus; omega
  have exp : 2^(T.card * L) < 2^n := by
    calc 2^(T.card * L) = ∏ _k ∈ T, 2^L := by rw [prod_const, mul_comm, pow_mul]
         _ ≤ ∏ k ∈ T, modulus k := prod_le_prod low
         _ ≤ z := Nat.le_of_dvd zp (dvd_product T (fun k hk => prime k (mem_filter.mp hk).1) div)
         _ < 2^n := zu
  exact (Nat.le_div_iff_mul_le hl).mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp exp).le

/-- Shifting modulo 2^k - 1 depends only on s mod k. -/
theorem rotate (s k y : ℕ) : (2^s * y) % modulus k = (2^(s%k) * y) % modulus k := by
  have h : 2^k ≡ 1 [MOD modulus k] :=
    ((Nat.modEq_iff_dvd' (show 1 ≤ 2^k by exact Nat.pow_pos (by decide))).mpr (dvd_refl _)).symm
  have he := (Nat.ModEq.refl (2^(s%k))).mul (h.pow (s/k))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at he
  exact he.mul (Nat.ModEq.refl y)

theorem isolate_residues (I K : Finset ℕ) (W : ℕ → Finset ℕ) (R : ℕ → ℕ → Finset ℕ)
    (goal : ℕ → ℕ → ℕ) (hl : 0 < L)
    (prime : ∀ k ∈ K, k.Prime) (large : ∀ k ∈ K, L < k)
    (size : ∀ s ∈ I, ∀ w ∈ W s, (R s w).card ≤ M)
    (hit : ∀ s ∈ I, ∀ w ∈ W s, goal s w ∈ R s w)
    (bounded : ∀ s ∈ I, ∀ w ∈ W s, ∀ x ∈ R s w, x < 2^n)
    (amplify : I.card * (2 * (M * (n / L)^t)) < K.card^t) :
    ∃ u ∈ samples K t, ∀ s ∈ I, ∃ V ⊆ W s, (W s).card ≤ 2 * V.card ∧
      ∀ w ∈ V, ∀ x, (x ∈ R s w ∧ ∀ k ∈ u, x % modulus k = goal s w % modulus k) ↔ x = goal s w := by
  exact isolate I K W R goal (fun k x => x % modulus k) size hit
    (fun s hs w hw x hx ne => residue_collisions K hl prime large (bounded s hs w hw x hx)
      (bounded s hs w hw _ (hit s hs w hw)) ne) amplify

#print axioms isolate
#print axioms isolate_code
#print axioms coprime_modulus
#print axioms residue_collisions
#print axioms rotate
#print axioms isolate_residues
end CellShift
