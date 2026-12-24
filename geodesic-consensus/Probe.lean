module

public import Degree

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I] {L : Set (Word I)} {D : Word I → Finset I}
  {A t : ℝ} {R U : Finset I} {x y : Word I}

lemma rate_union (ht : t ∈ Set.Ioc (0:ℝ) 1) : t+(1-t)*t ∈ Set.Ioc (0:ℝ) 1 := by
  exact ⟨add_pos_of_pos_of_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2) ht.1.le),
    by nlinarith [sq_nonneg (1-t)]⟩

lemma frozen_fair (t : ℝ) (S : Finset I) (x : Word I) (E : Set (Word I)) :
    frozen t S x E = toss univ t (fun R => fair fun z => bit (pin (R \ S) z x ∈ E)) := by
  apply toss_congr
  intro R _
  let u : Word I := fun _ => true
  let f := fun Z => bit (pin S x (resample x R Z) ∈ E)
  rw [← fair_mask u]
  have split : univ \ Rᶜ = R := by simp
  calc
    _ = toss univ (1/2) (fun Z => f (Z \ Rᶜ)) := by rw [toss_restrict,split]
    _ = _ := by
      apply toss_congr; intro Z _
      have e : pin S x (resample x R (Z \ Rᶜ)) = pin (R \ S) (realize u Z) x := by
        funext i
        by_cases hr : i ∈ R <;> by_cases hs : i ∈ S <;> simp [pin,resample,realize,u,hr,hs]
      unfold f; rw [e]

omit [Fintype I] in
lemma probe_miss (s W : Finset I) (t : ℝ) :
    toss s t (fun P => bit (Disjoint P W)) = (1-t)^(s ∩ W).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [toss_insert hi,ih]
    by_cases g : i ∈ W
    · have h (P : Finset I) : ¬Disjoint (insert i P) W := fun d => disjoint_left.mp d (mem_insert_self _ _) g
      simp only [h,bit_false,not_false_eq_true,toss_const,insert_inter_of_mem g,
        card_insert_of_notMem (show i ∉ s ∩ W by simp [hi]),pow_succ']
      ring
    · simp only [disjoint_insert_left,g,not_false_eq_true,true_and,ih,insert_inter_of_notMem g]; ring

/-- The two one-sided differences are measured before either endpoint is pinned. -/
def Stable (D : Word I → Finset I) (j : ℕ) (x y : Word I) :=
  (D x \ D y).card ≤ j ∧ (D y \ D x).card ≤ j

lemma Refresh.agree (h : Refresh L D A) (hx : h.good U x) (hy : h.good U y) (off : SameOff U y x) :
    Disjoint U (D x \ D y) := by
  have eq := (h.closed _ _ _ (h.common _ _ _ hx hy off)).1
  rw [h.aligned U _ hy,h.aligned U _ hx] at eq
  refine disjoint_left.mpr fun i hi he => ?_
  have g : i ∈ U \ D x := eq ▸ mem_sdiff.mpr ⟨hi,(mem_sdiff.mp he).2⟩
  exact (mem_sdiff.mp g).2 (mem_sdiff.mp he).1

lemma Refresh.point_drift (h : Refresh L D A) (ht : t ∈ Set.Ioc (0:ℝ) 1) (j : ℕ)
    (off : SameOff R y x) :
    bit (¬Stable D j x y) ≤ (1-t)^j + toss univ t (fun P =>
      bit (¬h.good (R ∪ P) x)+bit (¬h.good (R ∪ P) y)) := by
  let cost := fun P => bit (¬h.good (R ∪ P) x)+bit (¬h.good (R ∪ P) y)
  have pos (P) : 0 ≤ cost P := add_nonneg (bit_nonneg _) (bit_nonneg _)
  have hp : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  by_cases st : Stable D j x y
  · rw [bit_false (not_not.mpr st)]
    have q := toss_mono (s := univ) (f := fun _ => 0) (g := cost) hp (fun P _ => pos P)
    rw [toss_const] at q
    exact add_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) q
  have pick : ∃ W : Finset I, j < W.card ∧ ∀ P : Finset I,
      h.good (R ∪ P) x → h.good (R ∪ P) y → Disjoint P W := by
    have away (P : Finset I) : SameOff (R ∪ P) y x := fun i hi => off i (fun g => hi (mem_union_left _ g))
    unfold Stable at st
    by_cases a : (D x \ D y).card ≤ j
    · refine ⟨D y \ D x,lt_of_not_ge (fun b => st ⟨a,b⟩),?_⟩
      intro P gx gy
      exact (h.agree gy gx (fun i hi => (away P i hi).symm)).mono_left subset_union_right
    · exact ⟨D x \ D y,lt_of_not_ge a,fun P gx gy => (h.agree gx gy (away P)).mono_left subset_union_right⟩
  obtain ⟨W,big,miss⟩ := pick
  have p (P : Finset I) (_ : P ⊆ univ) : 1 ≤ bit (Disjoint P W) + cost P := by
    by_cases gx : h.good (R ∪ P) x
    · by_cases gy : h.good (R ∪ P) y
      · rw [bit_true (miss P gx gy)]; exact le_add_of_nonneg_right (pos _)
      · unfold cost; rw [bit_true gy]; linarith [bit_nonneg (Disjoint P W),bit_nonneg (¬h.good (R ∪ P) x)]
    · unfold cost; rw [bit_true gx]; linarith [bit_nonneg (Disjoint P W),bit_nonneg (¬h.good (R ∪ P) y)]
  have avg := toss_mono hp p
  rw [toss_const,toss_add,probe_miss,univ_inter] at avg
  rw [bit_true st]
  exact avg.trans (add_le_add_left (pow_le_pow_of_le_one (sub_nonneg.mpr ht.2) (by linarith [ht.1]) big.le) _)

def Refresh.drift (h : Refresh L D A) (t : ℝ) (j : ℕ) :=
  toss univ t fun R => fair fun x => fair fun z => bit (x ∈ L)*bit (¬Stable D j x (h.apply R x z))

lemma bit_and (P Q : Prop) : bit P * bit Q = bit (P ∧ Q) := by by_cases h : P <;> simp [h,bit]

/-- Average over the independent probe, using stationarity conditional on
both masks, not a marginal law conditioned on success. -/
theorem Refresh.drift_bound (h : Refresh L D A) (ht : t ∈ Set.Ioc (0:ℝ) 1) (j : ℕ) :
    h.drift t j ≤ (1-t)^j*density L + 2*(A*(t+(1-t)*t)*density L) := by
  let bad := fun U x => bit (¬h.good U x)
  let loss := fun U => fair fun x => bit (x ∈ L)*bad U x
  have fee : toss univ (t+(1-t)*t) loss ≤ A*(t+(1-t)*t)*density L := by
    unfold loss bad; simp_rw [bit_and]; exact h.price _ (rate_union ht)
  have change (R P : Finset I) :
      fair (fun x => fair fun z => bit (x ∈ L)*(bad (R ∪ P) x + bad (R ∪ P) (h.apply R x z))) =
      2*loss (R ∪ P) := by
    simp_rw [mul_add,fair_add,fair_const]
    rw [h.stationary]
    unfold loss; ring
  have one (R : Finset I) (_ : R ⊆ univ) :
      fair (fun x => fair fun z => bit (x ∈ L)*bit (¬Stable D j x (h.apply R x z))) ≤
      (1-t)^j*density L + 2*toss univ t (fun P => loss (R ∪ P)) := by
    rw [← toss_mul]
    simp_rw [← change R]
    rw [toss_fair]
    unfold density
    rw [← fair_mul,← fair_add]
    apply fair_mono; intro x
    rw [toss_fair,← fair_const (I := I) ((1-t)^j*bit (x ∈ L)),← fair_add]
    apply fair_mono; intro z
    have g := mul_le_mul_of_nonneg_left (h.point_drift ht j (h.outside R x z)) (bit_nonneg (x ∈ L))
    rw [mul_add,mul_comm _ ((1-t)^j),← toss_mul] at g
    exact g
  have avg := toss_mono ⟨ht.1.le,ht.2⟩ one
  rw [toss_add,toss_const,toss_mul,toss_union] at avg
  exact avg.trans (add_le_add_right (mul_le_mul_of_nonneg_left fee (by norm_num : (0:ℝ) ≤ 2)) _)

end
end GeodesicConsensus
