module

public import ChartMiddleCoupledLaw
public import ChartHighQuotientSeries

@[expose] public section
namespace SphericalCovering.ChartMiddle.Coupled
open ChartGaussian ChartGaussian.TestData ChartGaussian.Envelope ChartQuotient ChartHighQuotient
open ChartGaussian.Dirichlet Cost
open ChartGaussian.Moments.Mass.Taylor.JetBall (zero has_zero)

noncomputable section
variable {n k j N : ℕ} {s : Five Witness} {d : Data} {z : ℝ}

/-- Keep the centre polynomial signed. Only errors are accumulated in
absolute value. This is the exact endpoint recurrence at every fixed z. -/
def gather (f : Pattern → Ball) : Terms → Ball
  | [] => Ball.scalar 0
  | (i,p)::xs => (gather f xs).residual ⟨(f p).poly,|(f p).err|⟩ (-i)

lemma gather_eq (f : Pattern → Ball) (t : Terms) (z : ℝ) :
    contract (fun p => point (f p) z) t = point (gather f t) z := by
  induction t with
  | nil => simp [contract,gather,point,Ball.scalar,Ball.exactPoly]
  | cons a xs ih =>
    rcases a with ⟨i,p⟩
    have h₁ := congrArg Enclosure.lo ih
    have h₂ := congrArg Enclosure.hi ih
    simp only [contract,point,endpoint] at h₁ h₂
    simp only [contract,point,List.map_cons,List.sum_cons,endpoint,gather,Ball.residual,
      Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,abs_neg,h₁,h₂,← abs_mul]
    congr 1
    · rw [sub_mul,add_mul,min_def,abs_eq_max_neg,max_def]
      split_ifs <;> linarith
    · rw [sub_mul,add_mul,max_def,abs_eq_max_neg,max_def]
      split_ifs <;> linarith

lemma point_lower (A : Ball) (hz : |z| ≤ 1) :
    A.lower ((-1+1)/2) ((1- -1)/2) ≤ (point A z).lo := by
  have h : (Ball.exactPoly A.poly).Has z (A.poly.eval z) := by simp [Ball.exactPoly,Ball.Has]
  have h₁ := (h.bounds hz (by norm_num : z = (-1+1)/2+(1- -1)/2*z)).1
  simp only [Ball.lower,Ball.localPoly,Ball.exactPoly,sub_zero] at h₁
  exact sub_le_sub h₁ le_rfl

lemma point_upper (A : Ball) (hz : |z| ≤ 1) :
    magnitude (point A z) ≤ A.upperAbs ((-1+1)/2) ((1- -1)/2) := by
  rw [Ball.upperAbs,Model.local_full,magnitude,point]
  have h := weight_le A.poly hz
  exact max_le (by linarith only [(abs_le.mp h).1]) (by linarith only [(abs_le.mp h).2])

structure Dominates (g : Signed) (d : Data) : Prop where
  e : (d.e.lo:ℝ) ≤ g.e.lower ((-1+1)/2) ((1- -1)/2)
  ell : (d.ell.lo:ℝ) ≤ g.ell.lower ((-1+1)/2) ((1- -1)/2)
  cubic : ∀ a ∈ t3, (gather g.cubic a.2.2).upperAbs ((-1+1)/2) ((1- -1)/2) ≤
    magnitude (signed d.cubic a.2.2).real

lemma Dominates.comparison {g : Signed} (hg : Dominates g d) (hz : |z| ≤ 1)
    (h : Cost.valid n k N j s d = true) (hn : 8 ≤ n) (hj : j < N) (w : Fin 4 ↪ Fin n) :
    let b := (g.choice d.t w z).band k N j d.δ d.R s
    b.input.radialFactor * b.quartic + b.cubic < min (b.second b.a) (b.second b.b) := by
  have hs := Cost.sound h hn w
  simp only [Cost.valid,decide_eq_true_eq] at h
  obtain ⟨hk,hkn,hd,hr,hm,hy,hy',hv,hv',_⟩ := h
  intro b
  have hR : 0 ≤ b.R := by change 0 ≤ (d.R:ℝ); exact_mod_cast hr
  have hM : 0 ≤ b.m := by
    rw [show b.m = _ from (entry_cast d n k).symm]; exact_mod_cast hm
  have hY : 0 ≤ b.y := by change 0 ≤ edge n N (j+1); unfold edge; positivity
  have hrad : 0 ≤ b.input.radialFactor := by
    have hh : 0 < (k:ℝ) := by exact_mod_cast hk
    have hi : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hd' : n*(d.δ:ℝ) < k := by exact_mod_cast hd
    have h₁ := sub_nonneg.mpr hi
    have h₂ := sub_pos.mpr ((div_lt_one hh).mpr hd')
    dsimp only [radialFactor,risingEight,b,Signed.choice,Choice.band,Choice.input]
    positivity
  have hx : Cost.sum n b.R b.m b.y (fun p => point (g.cubic p) z) t3 ≤
      Cost.sum n b.R b.m b.y (fun p => (d.cubic p).real) t3 := by
    unfold Cost.sum
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply List.sum_le_sum
    intro a ha
    have hmag := hg.cubic a ha
    rw [signed_real] at hmag
    rw [gather_eq]
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((point_upper _ hz).trans hmag) (by positivity))
    cases a.1 <;> simp only [Row.cost] <;> positivity
  have hl (i : ℕ) (hi : i ≤ N) :
      (d.band w k N j s).second (((i:ℝ)/N)^2) ≤ b.second (((i:ℝ)/N)^2) := by
    have huv := pow_le_one₀ (by positivity : 0 ≤ (i:ℝ)/N)
      ((div_le_one (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))).mpr (by exact_mod_cast hi)) (n := 2)
    exact add_le_add (mul_le_mul_of_nonneg_right (hg.e.trans (point_lower _ hz)) (sub_nonneg.mpr huv))
      (mul_le_mul_of_nonneg_right (hg.ell.trans (point_lower _ hz)) (sq_nonneg _))
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (budget4 hn hR hM hY (quartic_compatible n s)) hrad)
    ((budget3 (by omega) hR hM hY (compatible n (fun p => point (g.cubic p) z))).trans hx))
    (lt_of_lt_of_le hs (min_le_min (hl j hj.le) (hl (j+1) hj)))

end

namespace Compute

def gather (f : Pattern → Model) : Terms → Model
  | [] => Model.scalar zero
  | (i,p)::xs => (gather f xs).residual ⟨(f p).poly,absBall (f p).err⟩ (rat (-i))

lemma gather_fits {f : Pattern → Model} {g : Pattern → Ball} (h : ∀ p, (f p).Fits (g p))
    (t : Terms) : (gather f t).Fits (Coupled.gather g t) := by
  induction t with
  | nil => exact Model.scalar_at has_zero
  | cons a xs ih =>
    rcases a with ⟨i,p⟩
    exact ih.residual ⟨(h p).poly,abs_at (h p).err⟩ (by simpa using rat_at (-i))

def liftBox (q : Box) := join (rat q.lo) (rat q.hi)

def signedModel (j : Bool) := if j then
    (Model.scalar (liftBox Regular.P)).mul else (Model.scalar (rat (1/2))).mul

def signedE (g : Proposal) := (signedModel true (g.e true).model).sub
  (signedModel false (g.e false).model)

def signedL (g : Proposal) := (signedModel true (g.ell true).model).sub
  (signedModel false (g.ell false).model)

def signedC (g : Proposal) (p : Pattern) :=
  ((Model.scalar (liftBox Regular.Q)).mul (g.cubic true p).model).sub
    ((Model.scalar (rat (1/6))).mul (g.cubic false p).model)

def bound (r : Box) := max (-r.lo) r.hi

def better (g : Proposal) (d : Data) :=
  le (rat d.e.lo) (signedE g).lower && le (rat d.ell.lo) (signedL g).lower &&
  t3.all fun a => le (gather (signedC g) a.2.2).upper (rat (bound (signed d.cubic a.2.2)))

lemma lift_at {q : Box} {x : ℝ} (h : Regular.At q x) : (liftBox q).Has x :=
  join_at (rat_at q.lo) (rat_at q.hi) h.1 h.2

lemma dominates {g : Proposal} {d : Data} (h : better g d = true) : Dominates (g.law.signed 5) d := by
  simp only [better,Bool.and_eq_true] at h
  have hs (f : Bool → Dyad) : ((signedModel true (f true).model).sub
      (signedModel false (f false).model)).Fits
      (combine (tangentP (5/2)) 2 (f true).ball (f false).ball) := by
    apply ((Model.scalar_at (lift_at Regular.tangent_at.1)).mul (f true).fits).sub
    exact (Model.scalar_at (by simpa using rat_at (1/2))).mul (f false).fits
  have hc (p : Pattern) : (signedC g p).Fits ((g.law.signed 5).cubic p) := by
    change (signedC g p).Fits (combine (tangentQ ((5:ℕ)/2)) 6 (g.cubic true p).ball (g.cubic false p).ball)
    rw [Nat.cast_ofNat]
    apply ((Model.scalar_at (lift_at Regular.tangent_at.2)).mul (g.cubic true p).fits).sub
    exact (Model.scalar_at (by simpa using rat_at (1/6))).mul (g.cubic false p).fits
  constructor
  · simpa only [Law.signed,Proposal.law,Nat.cast_ofNat] using le_at (rat_at d.e.lo) (hs g.e).lower h.1.1
  · simpa only [Law.signed,Proposal.law,Nat.cast_ofNat] using le_at (rat_at d.ell.lo) (hs g.ell).lower h.1.2
  · intro a ha
    have hi := le_at (gather_fits hc a.2.2).upper (rat_at _) (List.all_eq_true.mp h.2 a ha)
    simpa [bound,magnitude,Box.real] using hi

end Compute
end SphericalCovering.ChartMiddle.Coupled
