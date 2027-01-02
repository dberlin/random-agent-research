module

public import ChartJetPanel

@[expose] public section
namespace SphericalCovering.ChartEarly.Concentration.Jet
open ChartGaussian.Moments.Mass ChartGaussian.Moments.Mass.Taylor
open ChartGaussian.Moments.Mass.Taylor.Grid ChartGaussian.Moments.Mass.Taylor.JetBall

/-! The shared panels are valid at every lower row of the same parity.
After a few steps widen their constant terms to explicit dyadic anchors,
so that no kernel reduction has to replay the entire chain. -/

def encloses (a b : JetBall) :=
  decide (b.mid-b.err ≤ a.mid-a.err ∧ a.mid+a.err ≤ b.mid+b.err)

lemma encloses_sound {a b : JetBall} (h : encloses a b = true) : Covers a.span b.span := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true h
  apply And.intro <;> apply div_le_div_of_nonneg_right _ pos.le
  · exact_mod_cast hl
  · exact_mod_cast hu

abbrev Anchors := List (ℕ × ℕ)

def decode (xs : Anchors) (m : ℕ) : JetBall :=
  let p := xs[m/2]?.getD (0,0)
  ⟨p.1 * 2^2144,p.2 * 2^2144⟩

def check (n : ℕ) (f : ℕ → JetBall) (xs : Anchors) :=
  (List.range (n/2+1)).all fun i => encloses (f (2*i+n%2)) (decode xs (2*i+n%2))

variable {N n m i J : ℕ} {c z : ℚ} {s : Starts} {xs ys : Anchors}

lemma check_sound {j : Bool} (h : check n (s j) xs = true) (hm : Active n m) :
    Covers (s j m).span (decode xs m).span := by
  have hi := List.all_eq_true.mp h (m/2) (List.mem_range.mpr (by unfold Active at hm; omega))
  rw [show 2*(m/2)+n%2 = m by unfold Active at hm; omega] at hi
  exact encloses_sound hi

private lemma restrict (hN : Root N) (ha : Active N n) (hc : 0 ≤ c) (hu : c ≤ 34/100) :
    (panel N J c s).Ready n := by
  have h := panel_ready (J := J) (s := s) hN hc hu
  have h' (m) (hm : Active n m) : Active N m := ⟨hm.1.trans ha.1,hm.2.trans ha.2⟩
  exact ⟨h.radius,fun m hm => h.valid _ (h' m hm),fun j m hm => h.rows j _ (h' m hm)⟩

lemma beginChain (hN : Root N) (ha : Active N n) : Chain n (panel N J 0 start) := by
  refine Chain.start _ (restrict hN ha le_rfl (by norm_num)) (by simp [panel]) ?_
  intro j m _
  rw [panel_zero,← has_iff]
  have h := has_fraction (if j then 2*(m:ℤ) else 1) (by positivity : 0 < (2:ℕ)^m)
  cases j <;> simpa only [start,Bool.false_eq_true,ite_false,ite_true,Int.cast_one,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] using! h

lemma advance {d : ℚ} {s' : Starts} (hN : Root N) (ha : Active N n)
    (h : Chain n (panel N J c s)) (hd : 0 ≤ d) (hu : d ≤ 34/100) (hz : 0 ≤ z) (hz' : z ≤ 27/100)
    (he : d = c + radius N c*z)
    (w : ∀ j m, Active n m → Covers (move N J c s z j m).span (s' j m).span) :
    Chain n (panel N J d s') := by
  have hz₀ : (0:ℝ) ≤ z := by exact_mod_cast hz
  have hz₁ : (z:ℝ) ≤ 27/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr hz'
  refine Chain.step h _ (restrict hN ha hd hu) z (by rw [abs_of_nonneg hz₀]; linarith) ?_ ?_
  · change (d:ℝ) = (c:ℝ)+(radius N c:ℝ)*(z:ℝ)
    rw [he,Rat.cast_add,Rat.cast_mul]
  · intro j m hm
    rw [panel_zero]
    let a := column N J c (s j) m
    have hv := shift_covers (J := J) (d := a.decode) (M := a.max)
      (fun k _ => data_map a.jet a.max k) rfl hz hz'
    exact ⟨(w j m hm).1.trans hv.1,hv.2.trans (w j m hm).2⟩

def run (N J i : ℕ) (s : Starts) : ℕ → Starts
  | 0 => s
  | k+1 => move N J (center N (i+k)) (run N J i s k) (17/64)

lemma run_chain {k : ℕ} (hN : Root N) (ha : Active N n)
    (h : Chain n (panel N J (center N i) s)) (hi : i+k ≤ 25) :
    Chain n (panel N J (center N (i+k)) (run N J i s k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hd := center_bounds hN hi
    rw [run]
    exact advance hN ha (ih (by omega)) hd.1 hd.2 (by norm_num) (by norm_num)
      (center_succ N (i+k)) (fun _ _ _ => ⟨le_rfl,le_rfl⟩)

def load (xs ys : Anchors) : Starts := fun j => if j then decode ys else decode xs

lemma checkpoint {k : ℕ} (hN : Root N) (ha : Active N n)
    (h : Chain n (panel N J (center N i) s)) (hi : i+k+1 ≤ 25)
    (left : check n (run N J i s (k+1) false) xs = true)
    (right : check n (run N J i s (k+1) true) ys = true) :
    Chain n (panel N J (center N (i+k+1)) (load xs ys)) := by
  have hd := center_bounds hN hi
  apply advance hN ha (run_chain (k := k) hN ha h (by omega)) hd.1 hd.2
    (by norm_num) (by norm_num) (center_succ N (i+k))
  intro j m hm
  cases j
  · exact check_sound (s := run N J i s (k+1)) (j := false) left hm
  · exact check_sound (s := run N J i s (k+1)) (j := true) right hm

lemma at_center (h : Chain n (panel N J c s)) (ha : Active n m) (j : Bool) :
    (s j m).Has (X m j c) := by
  have he := h.sound ha (by norm_num : |(0:ℝ)| < 1) j
  have hz : (panel N J c s).c+(panel N J c s).r*0 = (c:ℝ) := by simp [panel]
  rw [hz,Panel.eval,Data.eval] at he
  simpa [has_iff,ChartGaussian.TestData.Enclosure.Contains,Finset.sum_range_succ',tail,
    not_le.mpr (zero_lt_one : (0:ℝ) < 1),panel_zero,ChartGaussian.TestData.Enclosure.lower] using he

end SphericalCovering.ChartEarly.Concentration.Jet
