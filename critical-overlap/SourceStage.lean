module
public import KilledKernel
public import BarrierLimit

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real Finset
open scoped Classical
variable (s : CriticalSource)

/-- The second letter coordinate is the reveal mask. -/
def stageHeight (b : ℕ) (B d l : ℝ) (y : Fin b → Bool × Bool) :=
  clippedHeight (s.peakChance b B (univ.filter fun i => (y i).2 = true)) d l

/-- Condition on the suffix and test its peak against the remaining headroom. -/
def stageMass (k b : ℕ) (H : (Fin b → Bool × Bool) → ℝ) (c : ℝ) (restrict : Bool) :=
  s.walk.avg b fun y => if restrict = true ∧ H y ≤ 0 then 0 else
    s.walk.run k (fun z => Walk.hit (s.walk.wall b y) (z + (c - H y))) (H y)

private lemma avg_suffix_first (k b : ℕ) (f : (Fin (k+b) → Bool × Bool) → ℝ) :
    s.walk.avg (k+b) f = s.walk.avg b fun y => s.walk.avg k fun x => f (Fin.append x y) := by
  rw [Walk.avg, ← Equiv.sum_comp (Fin.appendEquiv k b), Fintype.sum_prod_type, sum_comm, Walk.avg]
  refine sum_congr rfl fun y _ => ?_
  rw [Walk.avg, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change (∏ i, s.walk.w (Fin.append x y i)) * f (Fin.append x y) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ac_rfl

private lemma twoStage_append (k b : ℕ) (x : Fin k → Bool × Bool) (y : Fin b → Bool × Bool)
    (h c : ℝ) :
    s.twoStage (n := k+b) ⟨k, by omega⟩ (univ.filter fun i => (Fin.append x y i).2 = true)
      h c (fun i => (Fin.append x y i).1) ↔
    s.walk.above k h x ∧ s.walk.wall b y ≤ h + s.walk.pos k x + (c - h) := by
  let m : Mask (k+b) := univ.filter fun i => (Fin.append x y i).2 = true
  let v : Bits (k+b) := fun i => (Fin.append x y i).1
  have he : letters (k+b) m v = Fin.append x y := by funext i; simp [letters, m, v]
  have step (t : Time (k+b)) (a : ℝ) : score (s.law (k+b)) m v t ≤ a ↔
      0 ≤ a + ∑ i : Fin (k+b) with i.val < t.val, s.walk.z (Fin.append x y i) := by
    rw [← he, prefix_steps, ← sub_eq_add_neg, sub_nonneg]
  have left (t : Time k) : score (s.law (k+b)) m v ⟨t.val, by omega⟩ ≤ h ↔
      0 ≤ h + ∑ i : Fin k with i.val < t.val, s.walk.z (x i) := by
    have hl (i : Fin b) : ¬ k + i.val < t.val := by omega
    rw [step, sum_filter, Fin.sum_univ_add, sum_filter]
    simp [hl]
  have right (t : Time b) : score (s.law (k+b)) m v (Fin.natAdd k t) ≤ c ↔
      (∑ i : Fin b with i.val < t.val, s.walk.reversedSign.z (y i)) ≤
        h + s.walk.pos k x + (c - h) := by
    have hr (i : Fin k) : i.val < k + t.val := by omega
    simp only [Walk.reversedSign, sum_neg_distrib]
    rw [step, sum_filter, Fin.sum_univ_add, sum_filter]
    simp [hr, Walk.pos]
    constructor <;> intro ht <;> linarith only [ht]
  rw [Walk.wall, Walk.maxPos_le_iff]
  constructor
  · intro hs
    exact ⟨fun t => (left t).mp (hs.1 _ (by simp [Fin.le_def]; omega)),
      fun t => (right t).mp (hs.2 _ (by simp [Fin.le_def]))⟩
  · rintro ⟨hl,hr⟩
    constructor
    · intro t ht
      have ht' : t.val ≤ k := ht
      exact (left ⟨t.val, by omega⟩).mpr (hl _)
    · intro t ht
      have ht' : k ≤ t.val := ht
      let u : Time b := ⟨t.val-k, by omega⟩
      have hu : t = Fin.natAdd k u := Fin.ext (Nat.add_sub_of_le ht').symm
      rw [hu]
      exact (right u).mpr (hr u)

/-- The initial barrier and the weight can each depend on the clipped suffix height. -/
lemma stage_integral {n : ℕ} (k : Time n) (A d l c : ℝ) (start weight : ℝ → ℝ) :
    average (s.mask n) (fun m => weight (s.height k A d l m) *
      prob (s.law n) (s.twoStage k m (start (s.height k A d l m)) c)) =
    s.walk.avg (n-k.val) (fun y =>
      let H := s.stageHeight (n-k.val) (A + k.val * |log (1-s.a)|) d l y
      weight H * s.walk.run k.val (fun z => Walk.hit (s.walk.wall _ y) (z + (c - start H)))
        (start H)) := by
  obtain ⟨k,hk⟩ := k
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hk)
  dsimp only
  rw [Nat.add_sub_cancel_left]
  let H := s.height (n := k+b) ⟨k,hk⟩ A d l
  let f := fun (m : Mask (k+b)) (v : Bits (k+b)) =>
    weight (H m) * (if s.twoStage ⟨k,hk⟩ m (start (H m)) c v then 1 else 0)
  have he : average (s.mask (k+b)) (fun m => weight (H m) *
      prob (s.law (k+b)) (s.twoStage ⟨k,hk⟩ m (start (H m)) c)) =
      average (s.mask (k+b)) (fun m => expect (s.law (k+b)) (f m)) := by
    apply congrArg (average (s.mask (k+b))); funext m
    rw [prob, expect, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [f]
    split <;> simp [mul_comm]
  rw [he, average_expect, avg_suffix_first]
  apply congrArg (s.walk.avg b); funext y
  rw [Walk.run, ← Walk.avg_mul]
  apply congrArg (s.walk.avg k); funext x
  have hm : H (univ.filter fun i => (Fin.append x y i).2 = true) =
      s.stageHeight b (A + k * |log (1-s.a)|) d l y := by
    unfold H height freshChance stageHeight peakChance
    rw [suffixChance_split]
    have hm' : (univ.filter fun i => (Fin.append x y i).2 = true).preimage
        (Fin.natAdd k) (Fin.natAdd_injective b k).injOn = univ.filter fun i => (y i).2 = true := by
      ext i; simp
    rw [hm']
  simp only [f, hm, twoStage_append, Walk.alive, Walk.hit]
  simp only [ite_and, ite_mul, one_mul, zero_mul]

theorem highBarrier_eq (n : ℕ) :
    s.highBarrier n = s.stageMass (windowTime n).val (n-(windowTime n).val)
      (s.stageHeight (n-(windowTime n).val)
        (logLength n ^ 2 + (windowTime n).val * |log (1-s.a)|) (windowShift n) (logLength n))
      (logLength n) false := by
  simpa [highBarrier, stageMass] using s.stage_integral (windowTime n) (logLength n ^ 2)
    (windowShift n) (logLength n) (logLength n) id (fun _ => 1)

theorem lowBarrier_eq (n : ℕ) :
    s.lowBarrier n = s.stageMass (windowTime n).val (n-(windowTime n).val)
      (s.stageHeight (n-(windowTime n).val)
        (logLength n ^ 2 + (windowTime n).val * |log (1-s.a)|) (-windowShift n) (logLength n))
      (-3 * logLength n) true := by
  have he := s.stage_integral (windowTime n) (logLength n ^ 2) (-windowShift n) (logLength n)
    (-3 * logLength n) id (fun h => if h ≤ 0 then 0 else 1)
  simp only [id_eq, ite_mul, zero_mul, one_mul] at he
  unfold lowBarrier stageMass
  simp only [true_and]
  rw [← he]
  apply congrArg (average (s.mask n)); funext m
  by_cases h : s.height (windowTime n) (logLength n ^ 2) (-windowShift n) (logLength n) m ≤ 0
  · simp [prob, h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem weighted_eq (n : ℕ) (d : ℝ) :
    s.walk.survive n (logLength n ^ 2) * s.averageHeight n d =
      s.walk.avg (n-(windowTime n).val) (fun y =>
        s.stageHeight (n-(windowTime n).val)
          (logLength n ^ 2 + (windowTime n).val * |log (1-s.a)|) d (logLength n) y *
        s.walk.run (windowTime n).val (Walk.hit (s.walk.wall _ y)) (logLength n ^ 2)) := by
  let A := logLength n ^ 2
  have hp : 0 < s.walk.survive n A := by
    obtain ⟨c,_,hc,_,hl⟩ := s.walk.survival_order
    apply lt_of_lt_of_le _ (s.walk.survive_prefix_le le_rfl (sq_nonneg (logLength n)))
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [Walk.survive, Walk.avg, Walk.alive, Walk.above]
    · exact pos_of_mul_pos_left (hc.trans_le (hl n hn).1) (sqrt_nonneg _)
  have he := s.stage_integral (windowTime n) A d (logLength n) A (fun _ => A) id
  simp only [id_eq, sub_self, add_zero] at he
  rw [← he, averageHeight, mul_sum, average]
  refine sum_congr rfl fun m _ => ?_
  have hs : survivalMass (s.mask n) (s.peakChance n A) = s.walk.survive n A :=
    s.peak_survival n A
  have ht : s.twoStage (windowTime n) m A A = fun x => peak (s.law n) m x ≤ A := by
    funext x; apply propext
    constructor
    · intro h
      unfold peak
      rcases le_total (tau (s.law n) m x) (windowTime n) with ht|ht
      · exact h.1 _ ht
      · exact h.2 _ ht
    · intro h
      exact ⟨fun t _ => (score_le_peak _ _ _ t).trans h,
        fun t _ => (score_le_peak _ _ _ t).trans h⟩
  rw [largeTilt, tiltedMask, hs, ← mul_assoc, mul_div_cancel₀ _ hp.ne', ht, peakChance]
  ac_rfl

end
end CriticalOverlap.CriticalSource
