module

public import Potential

@[expose] public section

namespace GeodesicConsensus
open Finset Real
open scoped Classical
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {owner : J → Option I} {orig : Word I → Word J} {f : Word J → Bool} {d : Bool}
  {C : Set (Word I)} {k K u n : ℕ} {c : ℝ} {s t : Slice owner orig} {mark : Word J}

lemma sign_choice (L : Set (Word I)) (R : Finset I) :
    ∃ a, density L ≤ density (cylinder L R a) := by
  obtain ⟨a,_,best⟩ := exists_max_image univ (fun z => density (cylinder L R z)) univ_nonempty
  refine ⟨a,?_⟩
  have avg := fair_mono (f := fun z => density (cylinder L R z))
    (g := fun _ => density (cylinder L R a)) (fun z => best z (mem_univ _))
  rw [fair_const] at avg
  rw [density,← fair_pin R]
  exact avg

lemma rate_short (H : Set (Word I)) (start : floorMass u/4 ≤ density H)
    (stop : density H < 1-floorMass u/16) :
    0 < rare H ∧ -log (rare H)*sparseRate u ≤ 1 := by
  have pos := floorMass_pos u
  have mass : floorMass u/16 ≤ rare H := le_min (by linarith) (by linarith)
  have scale1 : (1:ℝ) ≤ scale u := by exact_mod_cast (show 1 ≤ scale u from le_trans (by omega) (scale_lower u))
  have price : (depth u:ℝ)+4 ≤ 64*signCost u := by
    unfold signCost; push_cast; nlinarith [show (0:ℝ) ≤ depth u by positivity]
  refine ⟨by linarith,?_⟩
  unfold sparseRate
  rw [← mul_div_assoc,div_le_iff₀ (by linarith [show (0:ℝ) ≤ depth u by positivity])]
  linarith [log_bound mass]

/-- A progression that can be concatenated even when the threshold has
already been reached. Never evaluate the potential at the terminal endpoint. -/
def Progress (u i : ℕ) (a b : ℝ) := a ≤ b ∧
  (1-floorMass u/16 ≤ b ∨ potential a + i*(sparseRate u/256) ≤ potential b)

lemma Progress.trans {i j u : ℕ} {a b y : ℝ} (p : Progress u i a b) (q : Progress u j b y) :
    Progress u (i+j) a y := by
  refine ⟨p.1.trans q.1,?_⟩
  rcases p.2 with done | old
  · exact Or.inl (done.trans q.1)
  rcases q.2 with done | step
  · exact Or.inl done
  right; push_cast; linarith

namespace Source
variable (src : Source owner orig f C K u c)
include src

lemma push (paid : s.Pays mark n) (live : (1/2:ℝ)^(4*depth u) ≤ density (s.live f d))
    (start : floorMass u/4 ≤ density (s.high f C k)) :
    ∃ t : Slice owner orig, t.Pays mark (n+1) ∧ density (s.live f d)/2 ≤ density (t.live f d) ∧
      Progress u 1 (density (s.high f C k)) (density (t.high f C k)) := by
  by_cases done : 1-floorMass u/16 ≤ density (s.high f C k)
  · exact ⟨s,paid.mono (by omega),by linarith [density_nonneg (s.live f d)],le_rfl,Or.inl done⟩
  have stop := lt_of_not_ge done
  obtain ⟨pos,short⟩ := rate_short _ start stop
  have supply := s.service src.base src.low src.range src.mass src.fits live mark
  obtain ⟨R,ok,gain⟩ := supply.advance _ pos short
  have choose : ∃ w : Word J, (s.put R w).Pays mark (n+1) ∧
      density (s.live f d)/2 ≤ density ((s.put R w).live f d) := by
    rcases ok with single | survives
    · obtain ⟨a,good⟩ := sign_choice (s.live f d) R
      refine ⟨orig a,(paid.put src.base R a).mono (by omega),?_⟩
      rw [s.put_sign src.base]; linarith [density_nonneg (s.live f d)]
    · exact ⟨mark,(paid.prescribe R).mono (by omega),survives⟩
  obtain ⟨w,cost,kept⟩ := choose
  have ext := s.extends_put R w
  have inc := ext.high (f := f) (C := C) (k := k) src.base
  refine ⟨s.put R w,cost,kept,inc,or_iff_not_imp_left.mpr ?_⟩
  intro notFull
  have upper : density ((s.put R w).high f C k) < 1 := by linarith [floorMass_pos u]
  rw [Nat.cast_one,one_mul]
  apply potential_step (by linarith [floorMass_pos u]) upper (sparseRate_mem u) inc short
  exact gain.trans (fair_mono fun _ => bit_mono (fun e => ext.project src.base subset_union_right e))

lemma steps (paid : s.Pays mark n) (live : floorMass u ≤ density (s.live f d))
    (start : floorMass u/4 ≤ density (s.high f C k)) (i : ℕ) (hi : i ≤ depth u) :
    ∃ t : Slice owner orig, t.Pays mark (n+i) ∧ (1/2:ℝ)^(depth u+i) ≤ density (t.live f d) ∧
      Progress u i (density (s.high f C k)) (density (t.high f C k)) := by
  induction i with
  | zero => exact ⟨s,paid,live,le_rfl,Or.inr (by simp)⟩
  | succ i ih =>
    obtain ⟨v,pv,lv,progress⟩ := ih (by omega)
    have mass : (1/2:ℝ)^(4*depth u) ≤ density (v.live f d) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans lv
    obtain ⟨w,pw,lw,step⟩ := src.push pv mass (start.trans progress.1)
    refine ⟨w,by simpa [add_assoc] using pw,?_,progress.trans step⟩
    rw [← add_assoc,pow_succ]; linarith

/-- At the end of a batch the lower bound on live mass may be only 2^(-2h).
Reset without losing the progress made during these h steps. -/
lemma batch (paid : s.Pays mark n) (live : floorMass u ≤ density (s.live f d))
    (start : floorMass u/4 ≤ density (s.high f C k)) :
    ∃ t : Slice owner orig, t.Pays mark (n+(depth u+signCost u)) ∧ floorMass u ≤ density (t.live f d) ∧
      Progress u (depth u) (density (s.high f C k)) (density (t.high f C k)) := by
  obtain ⟨v,pv,lv,progress⟩ := src.steps paid live start _ le_rfl
  have mass : (1/2:ℝ)^(4*depth u) ≤ density (v.live f d) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans lv
  obtain ⟨R,cost,a,raised⟩ := (v.service src.base src.low src.range src.mass src.fits mass mark).reset
  let w := v.put R (orig a)
  have inc := (v.extends_put R (orig a)).high (f := f) (C := C) (k := k) src.base
  refine ⟨w,(pv.put src.base R a).mono (by omega),?_,progress.1.trans inc,?_⟩
  · unfold w; rw [v.put_sign src.base]; exact raised.le
  rcases progress.2 with done | gain
  · exact Or.inl (done.trans inc)
  refine or_iff_not_imp_left.mpr (fun e => gain.trans (potential_mono ?_ ?_ inc))
  · linarith [progress.1,floorMass_pos u]
  · change ¬1-floorMass u/16 ≤ density ((v.put R (orig a)).high f C k) at e
    linarith [floorMass_pos u]

end Source
end
end GeodesicConsensus
