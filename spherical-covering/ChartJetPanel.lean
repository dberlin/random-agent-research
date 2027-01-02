module

public import ChartJetRow
public import ChartJetWeights
public import ChartJetShift
public import ChartPanels

@[expose] public section
namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
open SphericalCovering.ChartGaussian.Moments.Mass.Taylor.Grid

/-- A column is the two simultaneous Taylor recurrences at a fixed
moment order and the majorant in units of `1/scale`. -/
structure Column where
  jet : List Entry
  max : ℕ

def base : Column := ⟨[],0⟩

def grow (u : Weights) (J : ℕ) (s : JetBall) (a : Column) : Column :=
  ⟨run u J s a.jet,u.major s.mag a.max⟩

def column (N J : ℕ) (c : ℚ) (s : ℕ → JetBall) : ℕ → Column
  | 0 => grow (weights N 0 c) J (s 0) base
  | 1 => grow (weights N 1 c) J (s 1) base
  | m+2 => grow (weights N (m+2) c) J (s (m+2)) (column N J c s m)

abbrev Starts := Bool → ℕ → JetBall

noncomputable def Column.decode (a : Column) := data a.jet a.max

noncomputable def panel (N J : ℕ) (c : ℚ) (s : Starts) : Panel :=
  ⟨c,radius N c,J,fun j m => (column N J c (s j) m).decode⟩

variable {N J m i : ℕ} {c z : ℚ} {s : Starts}

lemma grow_check (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (hm : m ≤ N)
    (v : JetBall) (a : Column) : Check J (row m c (radius N c)) a.decode
      (grow (weights N m c) J v a).decode := by
  obtain ⟨hm₀,hm₁⟩ := weights_major hN hc hc' hm v.mag a.max
  apply run_check (safe hN hc hc' hm) (weights_mem hN hc hc' hm) hm₁
  have he := div_le_div_of_nonneg_right (show (v.mag:ℝ) ≤ (weights N m c).major v.mag a.max by
    exact_mod_cast hm₀) pos.le
  exact ⟨(abs_le.mp ((mag_le v.lo).trans he)).1,(abs_le.mp ((mag_le v.hi).trans he)).2⟩

lemma panel_ready (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) :
    (panel N J c s).Ready N := by
  apply Grid.ready hN hc hc'
  intro j m hm
  match m with
  | 0 | 1 =>
    rw [ite_eq_left (by decide),← empty_data]
    exact grow_check hN hc hc' hm.1 _ base
  | m+2 =>
    rw [ite_eq_right (by omega),Nat.add_sub_cancel,column]
    exact grow_check hN hc hc' hm.1 _ _

lemma panel_zero (j : Bool) (m : ℕ) : ((panel N J c s).d j m).x 0 = (s j m).span := by
  change (data (column N J c (s j) m).jet _).x 0 = _
  match m with
  | 0 | 1 | m+2 => rw [column]; simp only [grow,data,first_run]

def start (j : Bool) (m : ℕ) := fraction (if j then 2*(m:ℤ) else 1) (2^m)

lemma start_chain (hN : Root N) : Chain N (panel N J 0 start) := by
  refine Chain.start _ (panel_ready hN le_rfl (by norm_num)) (by simp [panel]) ?_
  intro j m _
  rw [panel_zero,← has_iff]
  have h := has_fraction (if j then 2*(m:ℤ) else 1) (by positivity : 0 < (2:ℕ)^m)
  cases j <;> simpa only [start,Bool.false_eq_true,ite_false,ite_true,Int.cast_one,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] using! h

def move (N J : ℕ) (c : ℚ) (s : Starts) (z : ℚ) : Starts := fun j m =>
  let a := column N J c (s j) m
  shift J (a.jet.map Prod.fst) a.max z

lemma step_chain (hN : Root N) (h : Chain N (panel N J c s)) {d : ℚ} {D : ℕ}
    (hd : 0 ≤ d) (hd' : d ≤ 34/100) (hz : 0 ≤ z) (hz' : z ≤ 27/100)
    (he : d = c + radius N c*z) : Chain N (panel N D d (move N J c s z)) := by
  have hz₀ : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  have hz₁ : (z:ℝ) ≤ 27/100 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using Rat.cast_le (K := ℝ) |>.mpr hz'
  refine Chain.step h _ (panel_ready hN hd hd') z (by rw [abs_of_nonneg hz₀]; linarith) ?_ ?_
  · change (d:ℝ) = (c:ℝ)+(radius N c:ℝ)*(z:ℝ)
    rw [he,Rat.cast_add,Rat.cast_mul]
  · intro j m _
    rw [panel_zero]
    let a := column N J c (s j) m
    exact shift_covers (d := a.decode) (fun k _ => data_map a.jet a.max k) rfl hz hz'

/-- One shared trunk per parity, then one short branch per distinct
correlation. The truncation order is independent of the schedule. -/
def trunk (N J : ℕ) : ℕ → Starts
  | 0 => start
  | j+1 => move N J (center N j) (trunk N J j) (17/64)

theorem trunk_chain (hN : Root N) (hi : i ≤ 25) : Chain N (panel N J (center N i) (trunk N J i)) := by
  induction i with
  | zero => rw [center_zero,trunk]; exact start_chain hN
  | succ i ih =>
    obtain ⟨hl,hu⟩ := center_bounds hN hi
    rw [trunk]
    exact step_chain hN (ih (by omega)) hl hu (by norm_num) (by norm_num) (center_succ N i)

def branch (N J i : ℕ) :=
  move N J (center N (Grid.source i)) (trunk N J (Grid.source i)) (Grid.step N i)

theorem branch_chain (hN : Root N) (hi : 12 ≤ i) (hi' : i ≤ 85) (d : ℕ) :
    Chain N (panel N d (target i) (branch N J i)) := by
  have ht := target_bounds hi hi'
  have hz := step_bound hN hi'
  have hs := trunk_chain (J := J) hN (source_le i)
  have hl : 0 ≤ target i := le_trans (by norm_num) ht.1
  unfold branch
  exact step_chain hN hs hl ht.2 hz.1 hz.2.le (target_eq hN i)

end SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
