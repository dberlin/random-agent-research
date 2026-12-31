module

public import SeedSelection
public import SeedColors

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {I J K : Type} {m : ℕ} [Fintype K]

def mean (q : Fin m → K × K → ℝ) := (∑ j, ∑ r, weight r * q j r) / m

variable [_root_.Field K]

lemma ceiling (hm : 0 < m) {q : Fin m → K × K → ℝ} (h : ∀ j r, q j r ≤ 1) : mean q ≤ 1 := by
  apply (div_le_one (by exact_mod_cast hm : (0:ℝ) < m)).mpr
  refine le_trans (b:=∑ _j : Fin m, (1:ℝ)) (sum_le_sum ?_) (by simp)
  exact fun j _ => (sum_le_sum fun r _ => mul_le_of_le_one_right (nn r) (h j r)).trans_eq (total K)

variable [Fintype J]

lemma floor (a : J ↪ K) (order : K ≃ Fin (2^m)) (hm : m = levels (Fintype.card J))
    (T : Finset J) (ht : T.Nonempty) {q : Fin m → K × K → ℝ} (pos : ∀ j r, 0 ≤ q j r)
    (single : ∀ j r, (hits T (draws a (prefixSet order j) r)).card = 1 → 1/9 ≤ q j r) :
    1/(72*m) ≤ mean q := by
  obtain ⟨j,hj,hlo,hhi⟩ := choose_scale (card_pos.mpr ht) (card_le_univ T)
  let k : Fin m := ⟨j,by rw [hm]; exact mem_range.mp hj⟩
  have h := probability a order k T hlo hhi
  rw [← div_div,mean]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ r, weight r*q i r)
    (fun i _ => sum_nonneg fun r _ => mul_nonneg (nn r) (pos i r)) (mem_univ k))
  refine le_trans (b:=(∑ r, if (hits T (draws a (prefixSet order k) r)).card = 1 then weight r
    else 0)*(1/9)) (by linarith only [h]) ?_
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  split
  · exact mul_le_mul_of_nonneg_left (single k r (by assumption)) (nn r)
  · rw [zero_mul]; exact mul_nonneg (nn r) (pos k r)

variable [Fintype I]

/-- The transfer with *only* the affine selection and Walsh color seeds,
    before expansion into literal lists. -/
theorem restricted {w d : ℕ} (T : Cube I → Finset J) (hj : 0 < Fintype.card J)
    (terms : ∀ i, Deg (ordinary I).coord w (mask T i))
    (a : J ↪ K) (order : K ≃ Fin (2^m)) (A : J ↪ Finset (Fin m)) (hm : m = levels (Fintype.card J))
    (low : ∀ j r σ, bdeg (colored T (draws a (prefixSet order j) r) (paint A σ)) ≤ d) :
    ∃ p, Deg (ordinary I).coord (w+2*d) p ∧ ∀ x,
      |p x - (if (T x).Nonempty then 1 else 0)| ≤ 1/2 - 1/(288*m) := by
  choose q hq pos bound vanish gain using fun j r => masked terms A _ (low j r)
  let γ : ℝ := 1/(72*m)
  let u := fun x => mean (fun j r => q j r x)
  have hn : 0 < m := hm.symm ▸ levels_pos hj
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hn
  have room : γ ≤ 1 := by unfold γ; rw [div_le_one (by positivity)]; linarith
  have eq : (1:ℝ)/(288*m) = γ/4 := by unfold γ; ring
  have deg : Deg (ordinary I).coord (w+2*d) u :=
    (Deg.sum univ (fun j x => ∑ r, weight r*q j r x) (fun j _ =>
      Deg.sum univ (fun r x => weight r*q j r x) (fun r _ => (hq j r).smul _))).div _
  refine ⟨fun x => (1-γ/2+u x)/2,((Deg.constant _).add deg).div _,fun x => ?_⟩
  rw [eq,abs_le]
  by_cases t : (T x).Nonempty
  · rw [ite_eq_left t]
    have lo : γ ≤ u x := floor a order hm (T x) t (fun j r => pos j r x) (fun j r => gain j r x)
    have hi : u x ≤ 1 := ceiling hn (fun j r => bound j r x)
    constructor <;> linarith
  · rw [ite_eq_right t]
    have he : u x = 0 := by simp [u,mean,fun j r => vanish j r x (not_nonempty_iff_eq_empty.mp t)]
    constructor <;> linarith

end PartialComposition.Isolation.Seed
