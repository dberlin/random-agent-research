module

public import ChartMiddleCoupled
public import ChartMiddleRegular
public import ChartHighQuotientBall

@[expose] public section
namespace SphericalCovering.ChartMiddle.Coupled
open ChartQuotient ChartHighQuotient ChartGaussian.Moments.Mass.Taylor ChartMiddle.Cost
open JetBall (zero one has_zero has_one)

structure Dyad where
  coeff : List ℤ
  err : ℕ

namespace Dyad

def encode (i : ℤ) := JetBall.fraction i (2^160)
noncomputable def num (i : ℤ) : ℝ := (i:ℝ)/(2^160:ℕ)

noncomputable def poly (s : List ℤ) : Polynomial ℝ :=
  s.foldr (fun i p => Polynomial.C (num i) + Polynomial.X * p) 0

noncomputable def ball (d : Dyad) : Ball := ⟨poly d.coeff,num d.err⟩
def model (d : Dyad) : Model := ⟨d.coeff.map encode,encode d.err⟩

lemma encode_at (i : ℤ) : (encode i).Has (num i) := JetBall.has_fraction i (by decide)

lemma fits (d : Dyad) : d.model.Fits d.ball := by
  refine ⟨?_,encode_at _⟩
  change Tracks (d.coeff.map encode) (poly d.coeff)
  induction d.coeff with
  | nil => exact .nil
  | cons x p ih => exact .cons (encode_at x) ih

end Dyad

abbrev Bank := ℕ → Bool → Pattern → Model

def Fits (x : Bank) (b : Table) := ∀ m j p, (x m j p).Fits (b m j p)

namespace Compute
variable {n m : ℕ} {j : Bool} {p : Pattern} {A : Ball} {b : Table} {a : Model} {x : Bank}

def scalar (m : ℕ) := Model.scalar (one.times m)
lemma scalar_fits (m : ℕ) : (scalar m).Fits (Ball.scalar m) :=
  Model.scalar_at (by simpa using has_one.times m)

def total (m : ℕ) (p : Pattern) (f : ℕ → Model) :=
  (p.foldr (fun e a => (f e).add a) (Model.scalar zero)).add
    ((Model.scalar ((one.times m).add (one.times p.length).neg)).mul (f 0))

lemma total_fits (m : ℕ) (p : Pattern) {f : ℕ → Model} {g : ℕ → Ball}
    (h : ∀ i, (f i).Fits (g i)) : (total m p f).Fits (Coupled.total m p g) := by
  have hh (q : Pattern) : (q.foldr (fun e a => (f e).add a) (Model.scalar zero)).Fits
      (q.foldr (fun e a => (g e).add a) (Ball.scalar 0)) := by
    induction q with
    | nil => exact Model.scalar_at has_zero
    | cons x q ih => exact (h x).add ih
  apply (hh p).add
  exact (Model.scalar_at (by simpa using minus (has_one.times m) (has_one.times p.length))).mul (h 0)

def src (x : Bank) (m : ℕ) (j : Bool) (p : Pattern) (e : ℕ) :=
  if e = 0 then (x m j p).sub (if j then x m false p else Model.scalar zero)
  else (scalar e).mul (x (m+1) j (drop p e))

lemma src_fits (h : Fits x b) (e : ℕ) : (src x m j p e).Fits (Coupled.src b m j p e) := by
  unfold src Coupled.src
  split
  · apply (h ..).sub; split
    · exact h ..
    · exact Model.scalar_at has_zero
  · exact (scalar_fits _).mul (h ..)

def pivotBall (a : Model) (m : ℕ) := (Model.scalar one).add ((scalar m).mul a)
def den (a : Model) (m : ℕ) := ((Model.scalar one).sub a).mul (pivotBall a m)

def num (x : Bank) (a : Model) (m : ℕ) (j : Bool) (p : Pattern) (e : ℕ) :=
  let q := drop p e
  let f := src x m j q
  ((pivotBall a m).mul (f (e-1))).sub (a.mul (total (m+1) q f))

lemma pivot_fits (ha : a.Fits A) (m : ℕ) : (pivotBall a m).Fits (Coupled.pivotBall A m) :=
  (Model.scalar_at has_one).add ((scalar_fits _).mul ha)

lemma den_fits (ha : a.Fits A) (m : ℕ) : (den a m).Fits (Coupled.den A m) :=
  ((Model.scalar_at has_one).sub ha).mul (pivot_fits ha _)

lemma num_fits (h : Fits x b) (ha : a.Fits A) (e : ℕ) :
    (num x a m j p e).Fits (Coupled.num b A m j p e) :=
  ((pivot_fits ha _).mul (src_fits h _)).sub (ha.mul (total_fits _ _ (src_fits h)))

def residual (N D P : Model) := N.sub (D.mul ⟨P.poly,zero⟩)

def close (N D P : Model) :=
  let lo := D.lower
  decide ((lo.err:ℤ) < lo.mid) && le (residual N D P).upper (lo.mul P.err)

lemma close_sound {N D P : Model} {R S T : Ball} (h : N.Fits R) (g : D.Fits S) (k : P.Fits T)
    (e : close N D P = true) : Close R S T := by
  simp only [close,Bool.and_eq_true,decide_eq_true_eq] at e
  have hx : 0 < D.lower.span.lo := div_pos (sub_pos.mpr (by exact_mod_cast e.1)) JetBall.pos
  have ht : (Model.mk P.poly zero).Fits (Ball.exactPoly T.poly) := ⟨k.poly,has_zero⟩
  exact ⟨hx.trans_le (JetBall.has_iff.mp g.lower).1,
    le_at (h.sub (g.mul ht)).upper (g.lower.mul k.err) e.2⟩

def accepts (n : ℕ) (x : Bank) (a : Model) :=
  (List.range 6).all fun t =>
    let m := n-t-1
    (Regular.patterns (6-t)).all fun p =>
      if Active n (m+1) p ∧ p.SortedGE then
        [false,true].all fun j => p.dedup.all fun e =>
          close (num x a m j p e) (den a m) (x (m+1) j p)
      else true

lemma checked (h : Fits x b) (ha : a.Fits A) (hc : accepts n x a = true) : Checked n b A := by
  intro m p he hs hp j e hm
  have hx := List.sum_pos p hp (List.ne_nil_of_mem hm)
  have hl : n-m-1 < 6 := by unfold Active at he; omega
  have ht := List.all_eq_true.mp hc (n-m-1) (List.mem_range.mpr hl)
  dsimp only at ht
  rw [show n-(n-m-1)-1 = m by unfold Active at he; omega] at ht
  have hk := List.all_eq_true.mp ht p (Regular.patterns_mem hp (by unfold Active at he; omega))
  rw [ite_eq_left ⟨he,hs⟩] at hk
  have hj := List.all_eq_true.mp hk j (by cases j <;> simp)
  exact close_sound (num_fits h ha _) (den_fits ha _) (h ..)
    (List.all_eq_true.mp hj e (List.mem_dedup.mpr hm))

end Compute
end SphericalCovering.ChartMiddle.Coupled
