import SparseLists
import BernoulliLayers
import EntropyEnvelope

namespace LocalAcceptance.Sparse
open Finset Real RestrictionEnvelope
open scoped Classical
noncomputable section
abbrev Word (m : ℕ) := GrowingBudget.Input m
variable {m r w : ℕ} {ι : Type}

def fiber (X : Finset (Word m)) (tag : Word m → ι) (t : ι) := X.filter fun x => tag x = t

def prob (Z : Finset (Word m)) (j : Fin m) (b : Bool) :=
  ((Z.filter fun x => x j = b).card : ℝ) / Z.card

def minority (Z : Finset (Word m)) (j : Fin m) := min (prob Z j false) (prob Z j true)

def density (Z : Finset (Word m)) (x : Word m) := ∏ j, prob Z j (x j)

def weight (Z : Finset (Word m)) (x : Word m) := Z.card * density Z x

def ref (X : Finset (Word m)) (tag : Word m → ι) (x : Word m) := weight (fiber X tag (tag x)) x

def charge (X : Finset (Word m)) (tag : Word m → ι) := ∑ x ∈ X, -log (ref X tag x)

def law (X : Finset (Word m)) (_ : ↥X) := (X.card : ℝ)⁻¹

def labels (L : GrowingBudget.Lists m r w) (I : Finset (Fin r)) (x : Word m) :=
  fun i => if i ∈ I then some (L.first x i) else none

def tagOf (L : GrowingBudget.Lists m r w) (F : Cube m) (I : Finset (Fin r)) (x : Word m) :=
  observation id (labels L I) F x

theorem tag_iff {L : GrowingBudget.Lists m r w} {F : Cube m} {I : Finset (Fin r)} {x y : Word m} :
    tagOf L F I x = tagOf L F I y ↔
      (∀ i ∈ I, L.first x i = L.first y i) ∧ ∀ j ∉ F, x j = y j := by
  simp only [tagOf,observation,labels,Prod.mk.injEq,funext_iff,id_eq]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨fun i hi => by simpa [hi,funext_iff] using h i,fun j hj => by simpa [hj] using e j⟩
  · rintro ⟨h,e⟩
    exact ⟨fun i => by by_cases hi : i ∈ I <;> simp [hi,funext_iff,h],
      fun j => by by_cases hj : j ∈ F <;> simp [hj,e]⟩

variable {X Z : Finset (Word m)} {tag : Word m → ι} {x : Word m}

theorem in_fiber {t : ι} : x ∈ fiber X tag t ↔ x ∈ X ∧ tag x = t := mem_filter
theorem mem_fiber (tag : Word m → ι) (hx : x ∈ X) : x ∈ fiber X tag (tag x) :=
  mem_filter.mpr ⟨hx,rfl⟩

theorem prob_nonneg (Z : Finset (Word m)) (i : Fin m) (b : Bool) : 0 ≤ prob Z i b := by
  unfold prob; positivity

theorem prob_le (Z : Finset (Word m)) (i : Fin m) (b : Bool) : prob Z i b ≤ 1 := by
  by_cases h : Z.Nonempty
  · rw [prob,div_le_one (by exact_mod_cast card_pos.mpr h : (0:ℝ) < Z.card)]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  · simp [prob,not_nonempty_iff_eq_empty.mp h]

theorem prob_pos (hx : x ∈ Z) (j : Fin m) : 0 < prob Z j (x j) := by
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩))

theorem complement_prob (h : Z.Nonempty) (j : Fin m) : prob Z j false + prob Z j true = 1 := by
  have he := card_filter_add_card_filter_not (s := Z) (fun y => y j = false)
  simp only [Bool.not_eq_false] at he
  rw [prob,prob,← add_div,← Nat.cast_add,he,div_self]
  exact_mod_cast (card_pos.mpr h).ne'

theorem weight_nonneg (Z : Finset (Word m)) (x : Word m) : 0 ≤ weight Z x :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => prob_nonneg ..)

theorem ref_pos (tag : Word m → ι) (hx : x ∈ X) : 0 < ref X tag x :=
  mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_fiber tag hx⟩))
    (prod_pos fun _ _ => prob_pos (mem_fiber tag hx) _)

theorem weight_total (Z : Finset (Word m)) : ∑ x, weight Z x = (Z.card:ℝ) := by
  by_cases h : Z.Nonempty
  · unfold weight density
    rw [← mul_sum,← Fintype.prod_sum (prob Z)]
    have he (j : Fin m) : ∑ b, prob Z j b = 1 := by
      simpa [Fintype.sum_bool,add_comm] using complement_prob h j
    rw [prod_eq_one (fun j _ => he j),mul_one]
  · simp [weight,not_nonempty_iff_eq_empty.mp h]

theorem fiber_sum [DecidableEq ι] (X : Finset (Word m)) (tag : Word m → ι) {M : Type} [AddCommMonoid M]
    (f : Word m → M) : ∑ t ∈ X.image tag, ∑ x ∈ fiber X tag t, f x = ∑ x ∈ X, f x :=
  by
    have he (t : ι) : fiber X tag t = X.filter (fun x => tag x = t) := by ext; simp [in_fiber]
    simp_rw [he]
    exact sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem tag h) f

theorem fiber_card [DecidableEq ι] (X : Finset (Word m)) (tag : Word m → ι) :
    ∑ t ∈ X.image tag, (fiber X tag t).card = X.card := by
  simpa using fiber_sum X tag (fun _ => (1:ℕ))

theorem ref_mass (X : Finset (Word m)) (tag : Word m → ι) : ∑ x ∈ X, ref X tag x ≤ X.card := by
  rw [← fiber_sum X tag,← fiber_card X tag,Nat.cast_sum]
  apply sum_le_sum
  intro t _
  calc
    _ = ∑ x ∈ fiber X tag t, weight (fiber X tag t) x :=
      sum_congr rfl (fun x hx => by rw [ref,(mem_filter.mp hx).2])
    _ ≤ ∑ x, weight (fiber X tag t) x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => weight_nonneg ..)
    _ = _ := weight_total _

theorem charge_nonneg (X : Finset (Word m)) (tag : Word m → ι) : 0 ≤ charge X tag := by
  have he := GrowingBudget.tilt X ∅ (empty_subset _) (ref X tag) (fun _ => ref_pos tag) (ref_mass _ _) 0
  simpa [charge] using he

theorem law_sum (hX : X.Nonempty) : ∑ x, law X x = 1 := by
  have h : (X.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hX).ne'
  simp [law,h]

theorem uniform_fiber (X : Finset (Word m)) (tag : Word m → ι) (t : ι) :
    fibreMass (law X) (fun x : ↥X => tag x) t = (fiber X tag t).card * (X.card:ℝ)⁻¹ := by
  unfold fibreMass law
  change (∑ x ∈ X.attach, if tag x.val = t then (X.card:ℝ)⁻¹ else 0) = _
  rw [Finset.sum_attach X (fun x => if tag x = t then (X.card:ℝ)⁻¹ else 0),← sum_filter,
    sum_const,nsmul_eq_mul]
  rfl

private theorem pair_fiber (X : Finset (Word m)) (tag : Word m → ι) {κ : Type}
    (f : Word m → κ) (x : Word m) :
    fiber X (fun y => (tag y,f y)) (tag x,f x) = (fiber X tag (tag x)).filter (fun y => f y = f x) := by
  ext; simp [fiber,and_assoc]

theorem uniform_cond (X : Finset (Word m)) (tag : Word m → ι) {κ : Type} (f : Word m → κ) :
    conditionalEntropy (law X) (fun x : ↥X => f x) (fun x => tag x) * log 2 * X.card =
      ∑ x ∈ X, (log ((fiber X tag (tag x)).card:ℝ) -
        log (((fiber X tag (tag x)).filter fun y => f y = f x).card:ℝ)) := by
  by_cases h : X.Nonempty
  · have hp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    unfold conditionalEntropy
    rw [div_mul_cancel₀ _ (by positivity),sum_mul]
    rw [← Finset.sum_attach X (fun x => log ((fiber X tag (tag x)).card:ℝ) -
        log (((fiber X tag (tag x)).filter fun y => f y = f x).card:ℝ))]
    apply sum_congr rfl
    intro x _
    have h1 : (0:ℝ) < (fiber X tag (tag x)).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_fiber tag x.property⟩)
    have h2 : (0:ℝ) < ((fiber X tag (tag x)).filter fun y => f y = f x).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_fiber tag x.property,rfl⟩⟩)
    rw [uniform_fiber X tag,uniform_fiber X (fun y => (tag y,f y)),pair_fiber,
      log_mul h1.ne' (by positivity),log_mul h2.ne' (by positivity)]
    unfold law
    field_simp
    ring
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem uniform_whole (X : Finset (Word m)) (tag : Word m → ι) :
    conditionalEntropy (law X) (fun x : ↥X => x.val) (fun x => tag x) * log 2 * X.card =
      ∑ x ∈ X, log ((fiber X tag (tag x)).card:ℝ) := by
  rw [uniform_cond X tag (fun y => y)]
  apply sum_congr rfl
  intro x hx
  have hh : ((fiber X tag (tag x)).filter fun y => y = x) = {x} := by
    ext; simp [fiber]; grind
  convert (show log ((fiber X tag (tag x)).card : ℝ) -
      log (((fiber X tag (tag x)).filter fun y => y = x).card:ℝ) =
      log ((fiber X tag (tag x)).card : ℝ) by rw [hh]; simp) using 1
  congr!

theorem uniform_bit (X : Finset (Word m)) (tag : Word m → ι) (j : Fin m) :
    conditionalEntropy (law X) (fun x : ↥X => x.val j) (fun x => tag x) * log 2 * X.card =
      ∑ x ∈ X, -log (prob (fiber X tag (tag x)) j (x j)) := by
  rw [uniform_cond X tag (fun x => x j)]
  apply sum_congr rfl
  intro x hx
  have h1 := card_pos.mpr (show (fiber X tag (tag x)).Nonempty from ⟨x,mem_fiber tag hx⟩)
  have h2 := card_pos.mpr (show ((fiber X tag (tag x)).filter fun y => y j = x j).Nonempty
    from ⟨x,mem_filter.mpr ⟨mem_fiber tag hx,rfl⟩⟩)
  rw [prob,log_div (by positivity) (by positivity),neg_sub]
  congr!

theorem charge_identity (X : Finset (Word m)) (tag : Word m → ι) :
    charge X tag = ((∑ j, conditionalEntropy (law X) (fun x : ↥X => x.val j) (fun x => tag x)) -
      conditionalEntropy (law X) (fun x : ↥X => x.val) (fun x => tag x)) * log 2 * X.card := by
  rw [sub_mul,sub_mul,uniform_whole X tag,sum_mul,sum_mul]
  simp_rw [uniform_bit X tag]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have hp := card_pos.mpr (show (fiber X tag (tag x)).Nonempty from ⟨x,mem_fiber tag hx⟩)
  have ht (j : Fin m) (_ : j ∈ (univ : Finset (Fin m))) := prob_pos (mem_fiber tag hx) j
  unfold ref weight density
  rw [log_mul (by positivity) (prod_pos ht).ne',log_prod (fun j hj => (ht j hj).ne'),sum_neg_distrib]
  ring

#print axioms charge_identity
#print axioms ref_mass
end
end LocalAcceptance.Sparse
