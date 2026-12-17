module

public import Posterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

/-- Exponential tilting transfers a small reference mass to the uniform
law. Reference weights are in units of one uniform atom. -/
theorem tilt {α : Type} (X F : Finset α) (hsub : F ⊆ X) (q : α → ℝ)
    (pos : ∀ x ∈ X, 0 < q x) (mass : ∑ x ∈ X, q x ≤ X.card) (t : ℝ) :
    (F.card:ℝ)*t ≤ (∑ x ∈ X, -log (q x)) + exp t * ∑ x ∈ F, q x := by
  classical
  have point (x) (hx : x ∈ X) : (if x ∈ F then t else 0) + 1 ≤
      -log (q x) + q x + (if x ∈ F then exp t*q x else 0) := by
    have hp := pos x hx
    by_cases h : x ∈ F
    · have hl := log_le_sub_one_of_pos (mul_pos (exp_pos t) hp)
      rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at hl
      rw [ite_eq_left h,ite_eq_left h]; linarith
    · rw [ite_eq_right h,ite_eq_right h]; linarith [log_le_sub_one_of_pos hp]
  have h := sum_le_sum point
  have ef : (X.filter fun x => x ∈ F) = F := by ext; simp; exact fun hx => hsub hx
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,ef,← mul_sum] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  linarith

namespace Law
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L)

/-- Product of conditional marginals, multiplied by the cell size. On
marked points this is the reciprocal likelihood ratio against uniform. -/
def reference (R : Finset (Fin r)) (x : Input m) : ℝ :=
  let C := μ.cell x (univ \ R)
  C.card * ∏ j ∈ μ.live, (((C.filter fun y => y j = x j).card:ℝ) / C.card)

theorem reference_pos (R : Finset (Fin r)) (x) (hx : x ∈ μ.X) : 0 < μ.reference R x := by
  classical
  have he : x ∈ μ.cell x (univ \ R) := mem_filter.mpr ⟨hx,fun _ _ => rfl⟩
  have hc := card_pos.mpr (show (μ.cell x (univ \ R)).Nonempty from ⟨x,he⟩)
  unfold reference
  refine mul_pos (by positivity) (prod_pos ?_)
  intro j _
  apply div_pos _ (by positivity)
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨he,rfl⟩⟩)
end Law

/-- A fair-mask decomposition of the product reference on eligible marked
points. Each layer has constant weight across its fair bits. Members
need not fill the subcube: missing or non-good strings need not be kept.
No layer is assumed to contain even two marked points. -/
structure Packing {m r w : ℕ} {L : Lists m r w} (μ : Law L) (R : Finset (Fin r))
    (s : Scale) (E : Finset (Input m)) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  anchors : ℕ
  Y : Finset (Input m)
  eligible : Y ⊆ μ.X
  outside : Disjoint Y E
  n : ℕ
  mask : Fin n → Finset (Fin m)
  members : Fin n → Finset (Input m)
  sub : ∀ i, members i ⊆ Y
  size : ∀ i, mask i ⊆ μ.live ∧ (mask i).card = a
  posterior : ∀ i, ∀ z ∈ members i, ∀ j ∈ mask i, 0 < μ.minority (z,j) (univ \ R)
  same : ∀ i, ∀ z ∈ members i, ∀ y ∈ members i,
    L.SameWhite R z y ∧ ∀ j ∉ mask i, y j = z j
  red : ∀ i, ∀ y ∈ members i, (mask i ∪ (μ.live ∩ R.biUnion (L.touched y))).card ≤ c
  weight : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  short : Input m → ℝ
  short_nonneg : ∀ x ∈ Y, 0 ≤ short x
  cover : ∀ x ∈ Y, μ.reference R x ≤ short x + ∑ i, if x ∈ members i then weight i else 0
  mass : ∑ x ∈ μ.X, μ.reference R x ≤ μ.X.card
  weights : (∑ i, weight i) * (2:ℝ)^a ≤ μ.X.card
  t : ℝ
  tpos : 0 < t
  /-- KL, shortage and counting errors fit below the available anchor mass. -/
  slack : (∑ x ∈ μ.X, -log (μ.reference R x)) +
      exp t * ((∑ x ∈ Y, short x) + d * (μ.X.card / (2:ℝ)^a)) ≤
      ((Y.card:ℝ)-anchors)*t
  margins : Margins μ.live.card a b c d anchors
  lower : exp (-(3 * (s.H:ℝ) * log 2)) * s.p * m ≤ a
  order : a ≤ b
  upper : (b:ℝ) ≤ 2 * s.p * m
  ratio : b ≤ 2^17 * s.H * a

namespace Packing
variable {m r w : ℕ} {L : Lists m r w} {μ : Law L} {R : Finset (Fin r)}
    {s : Scale} {E : Finset (Input m)} (W : Packing μ R s E)

def successful : Finset (Input m) := by
  classical
  exact W.Y.filter fun x => ∃ i, x ∈ W.members i ∧ W.d ≤ (W.members i).card

theorem many : W.anchors ≤ W.successful.card := by
  classical
  let F := W.Y \ W.successful
  have fy : F ⊆ W.Y := sdiff_subset
  have thin (i : Fin W.n) : ∑ x ∈ F, (if x ∈ W.members i then W.weight i else 0) ≤ W.d * W.weight i := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (W.nonneg i)
    apply Nat.cast_le.mpr
    by_cases hb : W.d ≤ (W.members i).card
    · have he : (F.filter fun x => x ∈ W.members i) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hx he
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hx
        exact hn (mem_filter.mpr ⟨hy,i,he,hb⟩)
      rw [he]; simp
    · exact (card_le_card (show (F.filter fun x => x ∈ W.members i) ⊆ W.members i from
        fun x h => (mem_filter.mp h).2)).trans (le_of_not_ge hb)
  have refBound : ∑ x ∈ F, μ.reference R x ≤ (∑ x ∈ W.Y, W.short x) +
      W.d * (μ.X.card / (2:ℝ)^W.a) := by
    apply (sum_le_sum fun x hx => W.cover x (fy hx)).trans
    rw [sum_add_distrib,sum_comm (s := F)]
    apply add_le_add (sum_le_sum_of_subset_of_nonneg fy (fun x hx _ => W.short_nonneg x hx))
    apply (sum_le_sum fun i _ => thin i).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr W.weights) (by positivity)
  have he := tilt μ.X F (fy.trans W.eligible) (μ.reference R) (μ.reference_pos R) W.mass W.t
  have step := (he.trans (add_le_add_right (mul_le_mul_of_nonneg_left refBound (exp_pos W.t).le) _)).trans W.slack
  have bound := le_of_mul_le_mul_right step W.tpos
  have sub : W.successful ⊆ W.Y := filter_subset _ _
  have hcard : (F.card:ℝ) = W.Y.card - (W.successful.card:ℝ) := by
    unfold F
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
  exact_mod_cast (show (W.anchors:ℝ) ≤ W.successful.card by linarith)

/-- Within one layer restriction to its mask is injective; the other bits
and the entire white label are shared. -/
theorem layer (i : Fin W.n) (z) (hz : z ∈ W.members i) (hc : W.d ≤ (W.members i).card) :
    ∃ U : Finset (Bits (W.mask i)), U.card = W.d ∧ ∀ u ∈ U,
      let y := fun j => if h : j ∈ W.mask i then u ⟨j,h⟩ else z j
      y ∈ L.domain ∧ L.SameWhite R z y ∧
        (W.mask i ∪ (μ.live ∩ R.biUnion (L.touched y))).card ≤ W.c := by
  classical
  let get := fun x : Input m => fun j : ↥(W.mask i) => x j
  have inj : Set.InjOn get (W.members i) := by
    intro x hx y hy eq
    funext j
    by_cases hj : j ∈ W.mask i
    · exact congrFun eq ⟨j,hj⟩
    · exact ((W.same i x hx y hy).2 j hj).symm
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq (hc.trans (card_image_iff.mpr inj).ge)
  refine ⟨U,card,?_⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hu)
  have eq : (fun j => if h : j ∈ W.mask i then get x ⟨j,h⟩ else z j) = x := by
    funext j
    split
    · rfl
    · exact ((W.same i z hz x hx).2 j (by assumption)).symm
  rw [eq]
  exact ⟨μ.marked (W.eligible (W.sub i hx)),(W.same i z hz x hx).1,W.red i x hx⟩

include W in
theorem toCells : Nonempty (Cells L s E) := by
  classical
  obtain ⟨Z,sub,card⟩ := exists_subset_card_eq W.many
  have data (z : Input m) : ∃ (A : Finset (Fin m)) (U : Finset (Bits A)), z ∈ Z →
      (A ⊆ μ.live ∧ A.card = W.a) ∧ U.card = W.d ∧
      (∀ j ∈ A, ∃ y ∈ L.domain, L.SameWhite R z y ∧ z j ≠ y j) ∧
      ∀ u ∈ U, let y := fun j => if h : j ∈ A then u ⟨j,h⟩ else z j
               y ∈ L.domain ∧ L.SameWhite R z y ∧
                 (A ∪ (μ.live ∩ R.biUnion (L.touched y))).card ≤ W.c := by
    by_cases hz : z ∈ Z
    · obtain ⟨i,hi,hc⟩ := (mem_filter.mp (sub hz)).2
      obtain ⟨U,hu,hm⟩ := W.layer i z hi hc
      refine ⟨W.mask i,U,fun _ => ⟨W.size i,hu,?_,hm⟩⟩
      intro j hj
      obtain ⟨y,hy,hs,hd⟩ := μ.varies (W.posterior i z hi j hj)
      exact ⟨y,μ.marked hy,hs,hd⟩
    · exact ⟨∅,∅,fun h => (hz h).elim⟩
  choose A U h using data
  have sy : Z ⊆ W.Y := sub.trans (filter_subset _ _)
  have sx := sy.trans W.eligible
  refine ⟨⟨μ.live,Z,sx.trans μ.marked,W.outside.mono_left sy,?_,R,W.a,W.b,W.c,W.d,A,U,
    fun z hz => (h z hz).1,fun z hz => (h z hz).2.1,fun z hz => (h z hz).2.2.1,
    fun z hz => (h z hz).2.2.2,?_,W.lower,W.order,W.upper,W.ratio⟩⟩
  · exact fun x hx y hy => μ.fixed x (sx hx) y (sx hy)
  · rw [card]; exact W.margins
end Packing

#print axioms tilt
#print axioms Packing.toCells
end GrowingBudget
