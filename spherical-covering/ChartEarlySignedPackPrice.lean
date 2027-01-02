module

public import ChartEarlySignedPackLedger
public import ChartEarlySignedRange
import all ChartEarlySignedFamily
import all ChartEarlySignedPrice

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed
open ChartGaussian ChartMiddle.Cost ChartMiddle.Cost.Compress DirectRows Family

namespace Pack
variable (v : Pack) (s : Sheet) (b : Band) (w : Strip)

def Q (t : Terms) := Routing.quotient (signed (v.mixed s.zero) t) s.den

def pass := decide (limit b w * bill t3 s.C (b.c w.y) + (limit b w)^2 * bill t4 (v.Q s) (b.q w.y) <
  min (leadAt s w.x) (leadAt s w.y))

def priced := decide (0 < s.den.lo) && mesh.all fun z => bands.all fun a => v.pass s a z

noncomputable section

private lemma quartic_bound (q : Envelope.Row 4 → Box) :
    (Routing.table Routing.quartic).bound (v.fourth s.zero s.den) (fun r => (q r).real) ≤
      (Routing.total t4 (v.Q s) q:ℝ) := by
  apply Routing.upper Routing.quartic _ (v.Q s)
  intro τ i hi
  have ht : terms t4[i].1 = t4[i].2.2 :=
    of_decide_eq_true (List.all_eq_true.mp check4 t4[i] (List.getElem_mem _))
  rw [fourth,coeff_eq (Routing.quartic.matchRow _ _ hi) (v.compatible s.zero) (by decide),ht,← signed_real]
  simp [Raised.quotient,Q,Routing.quotient,Box.real]

def box (u : ℝ) : Direct.Box 41 :=
  ⟨v.inputs u (input s) s.zero s.den,Routing.table Routing.cubic,Routing.table Routing.quartic,
    fun i => (symm (b.c w.y i)).real,fun i => (symm (b.q w.y i)).real,
    limit b w,(w.x:ℝ)^2/39,(w.y:ℝ)^2/39⟩

lemma passes (u : ℝ) (hb : b.valid = true) (hw : w.valid = true) (h : v.pass s b w = true) :
    (v.box s b w u).Passes := by
  obtain ⟨hx,hy,hr,_⟩ := (w.check hw).1
  have hcap := (of_decide_eq_true hb).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR : 0 ≤ (limit b w:ℝ) := Rat.cast_nonneg.mpr (le_min hr hcap)
  obtain ⟨hc,hq⟩ := b.nonneg hb (hx.trans hy)
  have a := max_le (Family.nonneg t3 s.C hc)
    ((Family.cubic_bound s _).trans (Rat.cast_le.mpr (Family.bound t3 s.C hc)))
  have d := max_le (Family.nonneg t4 (v.Q s) hq)
    ((v.quartic_bound s _).trans (Rat.cast_le.mpr (Family.bound t4 (v.Q s) hq)))
  have hp := Rat.cast_lt (K := ℝ) |>.mpr (of_decide_eq_true h)
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_min,
    ← Family.second s b w u,← Family.second s b w u] at hp
  exact ⟨le_rfl,rfl,lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left a hR)
    (mul_le_mul_of_nonneg_left d (sq_nonneg _))) hp⟩

end
end Pack
end SphericalCovering.ChartEarly.Signed
