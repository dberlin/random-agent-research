import SparsePosterior

namespace LocalAcceptance.Sparse
open Finset Real
open scoped Classical
noncomputable section
variable {m r w : ℕ} {s : Scale} {G : Program m} {L : GrowingBudget.Lists m r w}
  {F : Cube m} {R : Finset (Fin r)} {γ : ℝ} {X Z T : Finset (Word m)}

def available (F : Cube m) (Z : Finset (Word m)) (γ : ℝ) := F.filter fun j => γ ≤ minority Z j

def splitLaw (F : Cube m) (h : Z.Nonempty) (hγ : 0 ≤ γ) : GrowingBudget.BernoulliLayer m where
  p := prob Z
  nonneg := prob_nonneg Z
  norm := complement_prob h
  high := available F Z γ
  γ := γ
  pos := hγ
  both := by
    intro j hj b
    apply (mem_filter.mp hj).2.trans
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- If no anchor admits a dense fiber on any mask, that entire set of
anchors has small product mass, before any choice of the column. -/
theorem thin_mass (B : GrowingBudget.BernoulliLayer m) (a v : ℕ)
    (hhigh : (a:ℝ) ≤ B.γ * B.high.card)
    (thin : ∀ A ⊆ B.high, A.card = a → ∀ y : Word m,
      (T.filter fun x => ∀ j ∉ A, y j = x j).card ≤ v) :
    (∑ x ∈ T, ∏ j, B.p j (x j)) ≤ exp (-(1-log 2)*a) + v / (2:ℝ)^a := by
  have layer (u : Word m) : (∑ x ∈ T, B.prob u x) ≤
      (if (B.fair u).card < a then B.mass u else 0) + v / (2:ℝ)^a * B.mass u := by
    have hnn : 0 ≤ B.mass u := sum_nonneg fun _ _ => B.prob_nonneg ..
    split
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => B.prob_nonneg ..)).trans
        (le_add_of_nonneg_right (by positivity))
    · rename_i h
      rw [zero_add]
      obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (le_of_not_gt h)
      have hbound (y : Word m) :
          (∑ x ∈ T, if ∀ j ∉ A, y j = x j then B.prob u y / 2^A.card else 0) ≤
            v / (2:ℝ)^a * B.prob u y := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,hc]
        have hs := thin A (ha.trans (filter_subset ..)) hc y
        have := B.prob_nonneg u y
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq (by ring)
      refine (sum_le_sum (s := T) (fun x _ => B.cover (x := x) ha)).trans ?_
      rw [sum_comm]
      exact (sum_le_sum (fun y _ => hbound y)).trans_eq (by rw [← mul_sum]; rfl)
  simp_rw [← B.recover]
  rw [sum_comm]
  exact (sum_le_sum (fun u _ => layer u)).trans (by
    rw [sum_add_distrib,← mul_sum,B.normalized,mul_one]
    exact add_le_add (B.shortage a hhigh) le_rfl)

/-- Nonzero posterior minority rules out any test by the white paths. -/
theorem white_avoids (hx : x ∈ L.domain) (hγ : 0 < γ) {A : Cube m}
    (ha : A ⊆ available F (fiber L.domain (tagOf L F (univ \ R)) (tagOf L F (univ \ R) x)) γ)
    (i : Fin r) (hi : i ∉ R) : Disjoint (L.touched x i) A := by
  apply disjoint_left.mpr
  intro j hj hm
  let Z := fiber L.domain (tagOf L F (univ \ R)) (tagOf L F (univ \ R) x)
  have hpos : 0 < minority Z j := hγ.trans_le (mem_filter.mp (ha hm)).2
  have hbit : 0 < prob Z j (!(x j)) := hpos.trans_le (by cases x j <;>
    first | exact min_le_left _ _ | exact min_le_right _ _)
  have hne : (Z.filter fun y => y j = !(x j)).Nonempty := by
    by_contra hn
    rw [prob,not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_div] at hbit
    exact (lt_irrefl _) hbit
  obtain ⟨y,hy⟩ := hne
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  obtain ⟨hy,he⟩ := in_fiber.mp hy
  exact L.white_avoids hx hy (R := R) (fun l hl =>
    (tag_iff.mp he.symm).1 l (mem_sdiff.mpr ⟨mem_univ _,hl⟩)) (by simp [hd] : x j ≠ y j) hi hj

/-- Retain all anchors whose selected red supports fit the cap, and
whose white-label cell has enough uncertain live coordinates. -/
def candidates (s : Scale) (L : GrowingBudget.Lists m r w) (F : Cube m)
    (R : Finset (Fin r)) (γ : ℝ) :=
  let tag := tagOf L F (univ \ R)
  L.domain.filter fun x =>
    s.a + (F ∩ R.biUnion (L.touched x)).card ≤ s.u ∧
    (s.a:ℝ) ≤ γ * (available F (fiber L.domain tag (tag x)) γ).card

def successes (s : Scale) (f : Fin r → Segment G) (L : GrowingBudget.Lists m r w) (F : Cube m) :=
  L.domain.filter fun x => rich s G (colorings G (List.ofFn f)) ((word m).symm x) F

def lossRate (s : Scale) := exp (-(1-log 2)*s.a) + s.v / (2:ℝ)^s.a

theorem failure_mass {f : Fin r → Segment G} (hv : valid G (List.ofFn f))
    (paths : realizes f L) (hγ : 0 < γ) :
    let tag := tagOf L F (univ \ R)
    let T := candidates s L F R γ \ successes s f L F
    (∑ x ∈ T, ref L.domain tag x) ≤ L.domain.card * lossRate s := by
  intro tag T
  have sub : T ⊆ L.domain := sdiff_subset.trans (filter_subset _ _)
  have hnn : 0 ≤ lossRate s := by unfold lossRate; positivity
  have hcell (u) : (∑ x ∈ fiber T tag u, ref L.domain tag x) ≤
      (fiber L.domain tag u).card * lossRate s := by
    let Z := fiber L.domain tag u
    let S := fiber T tag u
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hx,he⟩ := in_fiber.mp hx
      have hz : Z.Nonempty := ⟨x,in_fiber.mpr ⟨sub hx,he⟩⟩
      let B := splitLaw F hz hγ.le
      have hh : (s.a:ℝ) ≤ γ * (available F Z γ).card := by
        have ht : (s.a:ℝ) ≤ γ * (available F (fiber L.domain tag (tag x)) γ).card :=
          (mem_filter.mp (mem_sdiff.mp hx).1).2.2
        rwa [he] at ht
      have thin (A) (ha : A ⊆ B.high) (hc : A.card = s.a) (y : Word m) :
          (S.filter fun z => ∀ j ∉ A, y j = z j).card ≤ s.v := by
        let V := S.filter fun z => ∀ j ∉ A, y j = z j
        by_contra! hvsmall
        obtain ⟨z,hz'⟩ := card_pos.mp (Nat.zero_le s.v |>.trans_lt hvsmall)
        obtain ⟨hz',he'⟩ := mem_filter.mp hz'
        obtain ⟨hz',ht⟩ := in_fiber.mp hz'
        have hw : ∀ i ∉ R, Disjoint (L.touched z i) A := by
          apply white_avoids (F := F) (sub hz') hγ
          change A ⊆ available F (fiber L.domain tag (tag z)) γ
          rw [ht]; exact ha
        apply (mem_sdiff.mp hz').2
        refine mem_filter.mpr ⟨sub hz',rich_of_variations hv paths (sub hz')
          (ha.trans (filter_subset ..)) hc R hw V hvsmall.le ?_⟩
        intro a hmem
        obtain ⟨hs,hy⟩ := mem_filter.mp hmem
        have hat := (in_fiber.mp hs).1
        refine ⟨sub hat,fun j hj => (hy j hj).symm.trans (he' j hj),?_⟩
        apply (card_union_le _ _).trans
        rw [hc]
        exact (mem_filter.mp (mem_sdiff.mp hat).1).2.1
      calc
        _ = Z.card * ∑ y ∈ S, density Z y := by
          rw [mul_sum]
          exact sum_congr rfl fun y hy => by rw [ref,(in_fiber.mp hy).2]; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (thin_mass B _ _ hh thin) (by positivity)
    · unfold S at h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty]; positivity
  have he : T.image tag ⊆ L.domain.image tag := image_subset_image sub
  calc
    _ = ∑ u ∈ T.image tag, ∑ x ∈ fiber T tag u, ref L.domain tag x := (fiber_sum T tag _).symm
    _ ≤ ∑ u ∈ T.image tag, (fiber L.domain tag u).card * lossRate s :=
      sum_le_sum fun u _ => hcell u
    _ ≤ ∑ u ∈ L.domain.image tag, (fiber L.domain tag u).card * lossRate s :=
      sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)
    _ = _ := by rw [← sum_mul,← Nat.cast_sum,fiber_card]

theorem variation_count {f : Fin r → Segment G} (hv : valid G (List.ofFn f))
    (paths : realizes f L) (hγ : 0 < γ) (s : Scale) (F : Cube m) (R : Finset (Fin r))
    {t : ℝ} (ht : 0 < t) :
    ((candidates s L F R γ).card : ℝ)*t ≤ (successes s f L F).card*t +
      charge L.domain (tagOf L F (univ \ R)) + exp t * (L.domain.card * lossRate s) := by
  let tag := tagOf L F (univ \ R)
  let U := candidates s L F R γ
  let V := successes s f L F
  have h := GrowingBudget.tilt L.domain (U \ V) (sdiff_subset.trans (filter_subset _ _))
    (ref L.domain tag) (fun _ => ref_pos tag) (ref_mass _ _) t
  have hmass := failure_mass (s := s) (F := F) (R := R) hv paths hγ
  have hh : ((U \ V).card:ℝ)*t ≤ charge L.domain tag + exp t * (L.domain.card * lossRate s) :=
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass (exp_pos _).le))
  have hc : (U.card:ℝ) ≤ (U \ V).card + (V.card:ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
  change (U.card:ℝ)*t ≤ V.card*t + charge L.domain tag + _
  linarith only [hh,mul_le_mul_of_nonneg_right hc ht.le]

#print axioms thin_mass
#print axioms variation_count
end
end LocalAcceptance.Sparse
