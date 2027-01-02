module

public import ChartEarlySignedDirect
import all ChartEarlySignedPrice
import all ChartEarlySignedCharges

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Family
open ChartGaussian ChartGaussian.Envelope ChartMiddle.Cost ChartMiddle.Cost.Compress
open DirectRows

structure Sheet where
  row : Data
  zero : Pattern → Box
  den : Box

variable (s : Sheet) (b : Band) (w : Strip)

def Sheet.C (t : Terms) := Routing.negative (signed s.row.cubic t)
def Sheet.Q (t : Terms) := Routing.quotient (signed (Raised.mixed s.zero) t) s.den

/-- Each fee includes both its census factor and the graph normalization.
The sign of every contributing moment is retained through the contraction. -/
def fees {k : ℕ} (t : Table k) (G : Terms → Box) :=
  t.map fun a => let x := G a.2.2
    (a.1,(a.2.1:ℚ)*max |x.lo| |x.hi| / 2^k)

def bill {k : ℕ} (t : Table k) (G : Terms → Box) (f : Envelope.Row k → ℚ) :=
  ((fees t G).map fun a => a.2 * f a.1).sum

def leadAt (x : ℚ) := s.row.e.lo*(1-x^2/39)+s.row.ell.lo*(x^2/39)

def passesAt := decide (limit b w * bill t3 s.C (b.c w.y) + (limit b w)^2 * bill t4 s.Q (b.q w.y) <
  min (leadAt s w.x) (leadAt s w.y))

def panel (ws : List Strip) := stripsCover 0 ws && decide (0 < s.den.lo) &&
  ws.all fun z => bands.all fun a => passesAt s a z

private lemma bound {k : ℕ} (t : Table k) (G : Terms → Box)
    {f : Envelope.Row k → ℚ} (hf : ∀ i, 0 ≤ f i) :
    Routing.total t G (fun i => symm (f i)) ≤ bill t G f := by
  rw [Routing.total,div_le_iff₀ (by positivity),bill,fees]
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    apply add_le_add _ ih
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
      (hf _)) (DirectRows.ceiling _ _ (hf _))) (Nat.cast_nonneg _)

private lemma nonneg {k : ℕ} (t : Table k) (G : Terms → Box)
    {f : Envelope.Row k → ℚ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ (bill t G f:ℝ) := by
  apply Rat.cast_nonneg.mpr
  apply le_trans _ (bound t G hf)
  unfold Routing.total
  apply div_nonneg _ (by positivity)
  apply List.sum_nonneg
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

noncomputable section

private lemma cubic_bound (c : Envelope.Row 3 → Box) :
    (Routing.table Routing.cubic).bound (fun τ => Direct.Table.negative
      (Envelope.coefficient (ChartMiddle.Cost.select 41 s.row.cubic) τ))
      (fun r => (c r).real) ≤ (Routing.total t3 s.C c:ℝ) := by
  apply Routing.upper Routing.cubic _ s.C
  intro τ i hi
  have ht : terms t3[i].1 = t3[i].2.2 :=
    of_decide_eq_true (List.all_eq_true.mp check3 t3[i] (List.getElem_mem _))
  rw [coeff_eq (Routing.cubic.matchRow _ _ hi) (select_compatible 41 s.row.cubic) (by decide),ht,← signed_real]
  simp [Direct.Table.negative,Sheet.C,Routing.negative,Box.real]

def input := (s.row.choice Window.sample).input 6 s.row.δ

def box (u : ℝ) : Direct.Box 41 :=
  ⟨Raised.inputs u (input s) s.zero s.den,Routing.table Routing.cubic,Routing.table Routing.quartic,
    fun i => (symm (b.c w.y i)).real,fun i => (symm (b.q w.y i)).real,
    limit b w,(w.x:ℝ)^2/39,(w.y:ℝ)^2/39⟩

private lemma second (u : ℝ) (x : ℚ) :
    (box s b w u).second ((x:ℝ)^2/39) = leadAt s x := by
  unfold leadAt
  push_cast
  rfl

lemma passes (u : ℝ) (hb : b.valid = true) (hw : w.valid = true) (h : passesAt s b w = true) :
    (box s b w u).Passes := by
  obtain ⟨hx,hy,hr,_⟩ := (w.check hw).1
  have hcap := (of_decide_eq_true hb).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR : 0 ≤ (limit b w:ℝ) := Rat.cast_nonneg.mpr (le_min hr hcap)
  obtain ⟨hc,hq⟩ := b.nonneg hb (hx.trans hy)
  have a := max_le (nonneg t3 s.C hc)
    ((cubic_bound s _).trans (Rat.cast_le.mpr (bound t3 s.C hc)))
  have d := max_le (nonneg t4 s.Q hq)
    ((Routing.quartic_bound s.zero s.den _).trans (Rat.cast_le.mpr (bound t4 s.Q hq)))
  have hp := Rat.cast_lt (K := ℝ) |>.mpr (of_decide_eq_true h)
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_min,
    ← second s b w u,← second s b w u] at hp
  exact ⟨le_rfl,rfl,lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left a hR)
    (mul_le_mul_of_nonneg_left d (sq_nonneg _))) hp⟩

end
end SphericalCovering.ChartEarly.Signed.Family
