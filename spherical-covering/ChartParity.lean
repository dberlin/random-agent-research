module

public import ChartHighRegularWindowScale

@[expose] public section
namespace SphericalCovering.ChartParity
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartHighRegularWindow ChartQuotient ChartHighQuotient ChartMiddle
open ChartMiddle.Cost
open ChartHighRegular (scaling scaled power_has)

variable {M N n J d : ℕ} {c w : ℚ} {a : Starts}

/-- Keep the common chain at its full height. A price only selects a row. -/
def path (hn : Active M n) (h : Chain M (panel (parityRoot n) d c a)) : PricePath n d c :=
  ⟨a,M,hn,h⟩

lemma price_fits {j : Bool} {u : Model} (hn : Active M n)
    (h : Chain M (panel (parityRoot n) d c a))
    (hu : fitsRow (parityRoot n) d n c w a j u = true) :
    u.Fits ((JetBall.price (path hn h) w).row j) := fitsRow_sound hu

/-- Both full and clipped charts use the actual correlation midpoint. -/
lemma shift {t : ℕ} {r : Seed} (d : ℕ) (hN : Grid.Root N) (ha : Active N M)
    (h : Chain M (panel N J (Grid.center N t) a)) (hc : 0 ≤ c) (hu : c ≤ 34/100)
    (ht : previous N c = t)
    (hq : included M (move N J (Grid.center N t) a (distance N c) false) r.q = true)
    (hp : included M (move N J (Grid.center N t) a (distance N c) true) r.p = true) :
    Chain M (panel N d c r.starts) := by
  obtain ⟨hl,hr⟩ := distance_bound hN hc hu
  have he : c = Grid.center N t + Grid.radius N (Grid.center N t)*distance N c := by
    have hpos := Grid.radius_pos hN (Grid.center_bounds hN (previous_le N c)).1
    rw [← ht,distance,mul_div_cancel₀ _ hpos.ne',add_sub_cancel]
  exact move_to d hN ha h hc hu hl hr he hq hp

/-- The dimension changes the normalized outputs but not the common moment bank. -/
def view (s : Window) (n : ℕ) (b : Bounds) : Window := { s with n := n, bounds := b }

/-- One test for each absolute row of the union of the degree-six cones. -/
def pivot (s : Window) (low m : ℕ) (j : Bool) :=
  (Regular.patterns 6).all fun p =>
    if (max low m + p.sum ≤ m+6 ∧ (m+p.sum)%2 = s.n%2) ∧ p.SortedGE then
      p.dedup.all fun e =>
        Coupled.Compute.close (Coupled.Compute.num s.bank s.affine (m-1) j p e)
          (Coupled.Compute.den s.affine (m-1)) (s.bank m j p)
    else true

private lemma positive {p : Pattern} {k : ℕ} (h : p ∈ Regular.patterns k) : ∀ i ∈ p, 0 < i := by
  induction k generalizing p with
  | zero => simp [Regular.patterns] at h; simp [h]
  | succ k ih =>
    rw [Regular.patterns,List.mem_cons] at h
    rcases h with rfl|h
    · simp
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.forall_mem_cons.mpr ⟨Nat.succ_pos _,ih hq⟩

variable {s : Window} {b : Bounds} {low : ℕ} {f : Flatten}

def PivotProof (s : Window) (low : ℕ) :=
  ∀ m, low ≤ m+5 → m ≤ s.n → ∀ j, pivot s low m j = true

lemma verified (hn : Active s.n n) (hl : low ≤ n) (h₆ : 6 ≤ low)
    (h : PivotProof s low) (hr : ∀ j, (view s n b).ratios j = true) :
    (view s n b).Verified := by
  refine ⟨?_,hr⟩
  intro j
  apply List.all_eq_true.mpr
  intro t ht
  have ht' := List.mem_range.mp ht
  apply List.all_eq_true.mpr
  intro p hp
  split
  · rename_i he
    change Coupled.Active n (n-t-1+1) p ∧ p.SortedGE at he
    have hm : n-t-1+1 = n-t := by omega
    have hc := List.all_eq_true.mp (h (n-t) (by omega) (by have := hn.1; omega) j) p
      (Regular.patterns_mem (positive hp) (by unfold Coupled.Active at he; omega))
    have hu : (max low (n-t)+p.sum ≤ n-t+6 ∧ (n-t+p.sum)%2 = s.n%2) ∧ p.SortedGE := by
      refine ⟨?_,he.2⟩
      unfold Coupled.Active at he
      have := hn.2
      omega
    rw [ite_eq_left hu] at hc
    change (p.dedup.all fun e =>
      Coupled.Compute.close (Coupled.Compute.num s.bank s.affine (n-t-1) j p e)
        (Coupled.Compute.den s.affine (n-t-1)) (s.bank (n-t-1+1) j p)) = true
    rw [hm]
    exact hc
  · rfl

/-- Raw masses at regular width are checked once per dimension in the union. -/
def raw (s : Window) (low : ℕ) (f : Flatten) (N d : ℕ) (a : Starts) (j : Bool) :=
  (List.range ((s.n-low+6)/2+1)).all fun k =>
    let m := s.n-2*k
    fitsRow N d m s.center s.width a j (f.raw m j)

/-- The factor from the block top down to n is constant across all moments
of a given dimension. Cancel it along with the shared positive flattening. -/
def normalize (s : Window) (n : ℕ) (f : Flatten) (m : ℕ) (j : Bool) :=
  let x := if j then (f.raw m true).sub ((Model.scalar (one.times m)).mul (f.raw m false))
    else f.raw m false
  ((f.multModel.mul (Flatten.ratio s n)).mul (Flatten.ratio {s with n := n} m)).mul x

def scale (s : Window) (n : ℕ) (f : Flatten) (j : Bool) :=
  (Flatten.rows {s with n := n}).all fun m =>
    ChartHighRegular.accepts (normalize s n f m j) (s.bank m j [])

private lemma normalize_fits (hn : Active s.n n) (hl : low ≤ n)
    (hr : 0 < Grid.radius N s.center) (h : ∀ j, raw s low f N d a j = true)
    {m : ℕ} (hm : Active n m) (he : n ≤ m+6) (j : Bool) :
    (normalize s n f m j).Fits
      (scaled (panel N d s.center a) (Flatten.site s N) n
        (f.mult.mul (scaling (panel N d s.center a) (Flatten.site s N) s.n n)) m j) := by
  have hw (j : Bool) : fitsRow N d m s.center s.width a j (f.raw m j) = true := by
    have hh := List.all_eq_true.mp (h j) ((s.n-m)/2)
      (List.mem_range.mpr (by unfold Active at *; omega))
    dsimp only at hh
    rw [show s.n-2*((s.n-m)/2) = m by unfold Active at *; omega] at hh
    exact hh
  have hv : (one.times m).Has m := by simpa only [one_mul] using has_one.times m
  apply ((f.mult_fits.mul (Flatten.ratio_fits (s := s) d a hr n)).mul
    (Flatten.ratio_fits (s := {s with n := n}) d a hr m)).mul
  have fit (k) := fitsRow_sound (hw k)
  unfold Flatten.site
  rw [Rat.cast_div]
  cases j
  · exact fit false
  · exact (fit true).sub ((Model.scalar_at hv).mul (fit false))

lemma ledger (hn : Active s.n n) (hl : low ≤ n) (hc : f.conditions s N = true)
    (hraw : ∀ j, raw s low f N d a j = true) (hs : ∀ j, scale s n f j = true)
    (chain : Chain s.n (panel N d s.center a)) : (view s n b).Ledger := by
  intro z hz
  obtain ⟨hf,ht,hr⟩ := of_decide_eq_true hc
  have ht' : |(Flatten.site s N:ℝ)| < 1 := by exact_mod_cast ht
  have hf' : |(f.slope:ℝ)| < 1 := by exact_mod_cast hf
  have ha : 0 < 1+(f.slope:ℝ)*z := by
    have hh : |(f.slope:ℝ)*z| < 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt hf'
    linarith only [(abs_lt.mp hh).1]
  let P := panel N d s.center a
  let τ : ℝ := Flatten.site s N
  have hp := (chain.valid hn (show |τ*z| < 1 by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ht')).1
  have hv : 0 < (1-P.c)/(2*Real.pi)+-(P.r*τ)/(2*Real.pi)*z := by
    rw [show (1-P.c)/(2*Real.pi)+-(P.r*τ)/(2*Real.pi)*z =
      (1-(P.c+P.r*(τ*z)))/(2*Real.pi) by ring]
    exact div_pos hp (by positivity)
  have hmult := (f.mult_at hz).mul (power_has hz
    (Ball.affine_has z ((1-P.c)/(2*Real.pi)) (-(P.r*τ)/(2*Real.pi))) ((s.n-n)/2)) hz
  refine ChartHighRegular.ledger (n := n) (b := fun m j => s.table m j [])
    (mult := f.mult.mul (scaling P τ s.n n)) chain hn hz ht' ?_ (by positivity) hmult ?_ ?_
  · intro m j
    exact div_nonneg (Nat.cast_nonneg _) JetBall.pos.le
  · intro m hm he hm' j x hx
    have hi : m ∈ Flatten.rows {s with n := n} :=
      List.mem_map.mpr ⟨(n-m)/2,List.mem_range.mpr (by omega),by dsimp; omega⟩
    exact ChartHighRegular.accepts_sound hz (normalize_fits hn hl hr hraw ⟨hm,hm'⟩ he j)
      (s.table_fits m j []) (List.all_eq_true.mp (hs j) m hi) hx
  · intro F hF
    rw [show ChartHighRegular.coord (panel N d s.center a) (Flatten.site s N) z = s.atZ z by
      simp only [ChartHighRegular.coord,JetBall.panel,Window.atZ,← mul_assoc,Flatten.site_eq hr]] at hF
    exact ⟨_,hF⟩

end SphericalCovering.ChartParity
