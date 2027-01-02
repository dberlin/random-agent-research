module

public import ChartEarlySignedPackMass

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Pack
open ChartGaussian ChartGaussian.Moments ChartMiddle ChartMiddle.Cost ChartMiddle.Regular
open ChartMiddle.Coupled (drop drop_shape sorted sum_eq)
open Raised (Bank source active)

def image (r : Pack) (j : ℕ) (b : Bank) (m : ℕ) (p : Pattern) (e : ℕ) :=
  let q := drop p e
  let f := source b m q
  let x := (r.knot j).1
  let a := (r.knot j).2
  scale (1/x) (sub (f (e-1)) (scale (a/(x+(m+1:ℚ)*a)) (sumBox (m+1) q f)))

def accepts (r : Pack) (j : ℕ) (b : Bank) :=
  [33,35,37,39,41].all (fun m => encloses (b m []) (r.seed j m)) &&
    (List.range 8).all fun t =>
      let m := 40-t
      (patterns (8-t)).all fun p =>
        if active (m+1) p ∧ p.SortedGE then
          p.dedup.all fun e => encloses (b (m+1) p) (r.image j b m p e)
        else true

variable {r : Pack} {j m : ℕ} {b : Bank} {p : Pattern} {F : Base}

private lemma from_seed (h : r.accepts j b = true) (hf : r.Nodes F) (hj : 1 ≤ j) (hu : j ≤ 19)
    (he : active m []) : At (b m []) (F (r.knot j).1 (r.knot j).2 m false) := by
  obtain ⟨hb,_⟩ := Bool.and_eq_true_iff.mp h
  simp only [active,List.sum_nil] at he
  exact encloses_at (List.all_eq_true.mp hb m (by simp; omega))
    (hf j hj hu m ⟨he.1,by omega⟩ (by omega))

private lemma from_pivot (h : r.accepts j b = true) (he : active (m+1) p) (hs : p.SortedGE)
    (hp : ∀ x ∈ p, 0 < x) {e : ℕ} (hi : e ∈ p) :
    encloses (b (m+1) p) (r.image j b m p e) = true := by
  obtain ⟨_,ht⟩ := Bool.and_eq_true_iff.mp h
  have hx := List.sum_pos p hp (List.ne_nil_of_mem hi)
  have hw := List.all_eq_true.mp ht (40-m) (List.mem_range.mpr (by unfold active at he; omega))
  dsimp only at hw
  rw [show 40-(40-m) = m by unfold active at he; omega] at hw
  have hg := List.all_eq_true.mp hw p (patterns_mem hp (by unfold active at he; omega))
  rw [ite_eq_left ⟨he,hs⟩] at hg
  exact List.all_eq_true.mp hg e (List.mem_dedup.mpr hi)

private lemma iterate_at (h : r.accepts j b = true) (hf : r.Nodes F) (hj : 1 ≤ j) (hu : j ≤ 19)
    {d : ℕ} {v : Fin m → ℕ} (hs : Shape v p) (hp : p.SortedGE) (he : active m p) (hd : p.sum ≤ d) :
    At (b m p) (iterate F (r.knot j).1 (r.knot j).2 d m false v) := by
  induction d generalizing m p with
  | zero =>
    have hh : p = [] := by by_contra hh; exact (List.sum_pos p hs.positive hh).not_ge hd
    subst p
    exact from_seed h hf hj hu he
  | succ d ih =>
    cases m with
    | zero => unfold active at he; omega
    | succ m =>
      rw [iterate,step]
      by_cases ha : ∃ i, v i ≠ 0
      · let i := pivot v ha
        let q := Moments.down v i
        have hi : v i ≠ 0 := pivot_ne _ _
        have hq : Shape q (drop p (v i)) := drop_shape hs hi
        have ht : (drop p (v i)).sum + 1 = p.sum := by
          rw [← sum_eq hs,← sum_eq hq]; exact down_sum hi
        let T := iterate F (r.knot j).1 (r.knot j).2 d
        let f := source b m (drop p (v i))
        have src (l : Fin (m+1)) : At (f (q l)) (sourceOf T false q l) := by
          unfold f Raised.source sourceOf
          split
          · next hl =>
            have hm : active m (drop p (v i)) := by unfold active at *; omega
            simpa only [Bool.false_eq_true,ite_false,sub_zero,T] using ih (hq.omit hl) (sorted _) hm (by omega)
          · next hl =>
            have hq' := drop_shape hq hl
            have hx : (drop (drop p (v i)) (q l)).sum + 1 = (drop p (v i)).sum := by
              rw [← sum_eq hq,← sum_eq hq']; exact down_sum hl
            have hm : active (m+1) (drop (drop p (v i)) (q l)) := by unfold active at *; omega
            have hh := ih hq' (sorted _) hm (by omega)
            simpa only [Rat.cast_natCast] using hh.scale (a := q l) (by positivity)
        have h₁ := src i
        rw [show q i = v i-1 by simp [q,Moments.down]] at h₁
        have h₂ := at_sum hq src
        have hx := Rat.cast_pos (K := ℝ) |>.mpr (r.knot_pos hj hu).1
        have hy := Rat.cast_pos (K := ℝ) |>.mpr (r.knot_pos hj hu).2
        let x := (r.knot j).1
        let a := (r.knot j).2
        have h₃ := h₁.sub (h₂.scale (a := a/(x+(m+1:ℚ)*a)) (by unfold a x; push_cast; positivity))
        have h₄ := h₃.scale (a := 1/x) (by unfold x; push_cast; positivity)
        rw [dite_eq_left ha]
        apply encloses_at (from_pivot h he hp hs.positive (hs.mem hi))
        convert h₄ using 1
        · rfl
        push_cast
        dsimp only [x,a,T,i,q]
        ring
      · simp only [dite_eq_right ha,hs.empty ha] at he ⊢
        exact from_seed h hf hj hu he

theorem positive_at (h : r.accepts j b = true) (hf : r.Nodes F) (hj : 1 ≤ j) (hu : j ≤ 19)
    {v : Fin 41 → ℕ} (hs : Shape v p) (hp : p.SortedGE) (hd : p.sum = 8) :
    At (b 41 p) (positive F (r.knot j).1 (r.knot j).2 v) := by
  have hx := Rat.cast_pos (K := ℝ) |>.mpr (r.knot_pos hj hu).1
  rw [Moments.positive,ite_eq_right hx.ne',Moments.evaluate,sum_eq hs]
  exact iterate_at h hf hj hu hs hp (by unfold active; rw [hd]; decide) le_rfl

structure Verified (r : Pack) : Prop where
  anchors : ∀ j, 1 ≤ j → j ≤ 19 → r.check j = true
  weights : ∀ j, 1 ≤ j → j ≤ 19 → r.weights j = true
  powers : ∀ j, 1 ≤ j → j ≤ 19 → r.accepts j (r.bank j) = true

def Fixed (r : Pack) (F : Base) := ∀ j, 1 ≤ j → j ≤ 19 → ∀ (v : Fin 41 → ℕ) (p : Pattern),
  Shape v p → p.SortedGE → p.sum = 8 →
    At (r.bank j 41 p) (Moments.positive F (r.knot j).1 (r.knot j).2 v)

theorem fixed (h : Raised.Trunk19) (ok : r.Verified) : Certified r.Fixed := by
  obtain ⟨l,hl,ht⟩ := certified h ok.anchors ok.weights
  exact ⟨l,hl,fun F hf j hj hu _ _ => positive_at (ok.powers j hj hu) (ht F hf) hj hu⟩

end SphericalCovering.ChartEarly.Signed.Pack
