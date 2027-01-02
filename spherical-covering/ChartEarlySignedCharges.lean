module

public import ChartEarlySignedPrice
public import ChartEarlySharpZero

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.DirectRows
open ChartGaussian ChartGaussian.Envelope ChartMiddle.Cost
open ChartEarly.Sharp (zero den)

/-- Each entry bounds its signed coefficient, after the full census count
and the power of two in the denominator. -/
def fee : {k : ℕ} → Row k → ℚ
  | _, .c1 => 3334/10^6
  | _, .c2 => 6186/10^6
  | _, .c3 => 2687/10^6
  | _, .c4 => 607/10^6
  | _, .c5 => 874/10^6
  | _, .h1 => 58175/10^8
  | _, .h2 => 119575/10^8
  | _, .h3 => 53668/10^8
  | _, .h4 => 78429/10^8
  | _, .h5 => 67293/10^8
  | _, .h6 => 58274/10^8
  | _, .h7 => 79586/10^8
  | _, .h8 => 9781/10^8
  | _, .h9 => 67293/10^8
  | _, .h10 => 34960/10^8
  | _, .h11 => 12484/10^8
  | _, .h12 => 61874/10^8
  | _, .h13 => 2446/10^8
  | _, .h14 => 8740/10^8
  | _, .h15 => 9056/10^8

variable {k : ℕ}

def chargeTest (t : Table k) (G : Terms → Box) :=
  t.all fun a => let b := G a.2.2
    decide ((a.2.1:ℚ) * max |b.lo| |b.hi| ≤ 2^k * fee a.1)

def cubes := fun t => Routing.negative (signed Window.cubic t)
def fourths := fun t => Routing.quotient (signed (Raised.mixed zero) t) den

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem checked3 : chargeTest t3 cubes = true := by decide +kernel
theorem checked4 : chargeTest t4 fourths = true := by decide +kernel

def symm (a : ℚ) : Box := ⟨-a,a⟩

def price (t : Table k) (f : Row k → ℚ) := (t.map fun a => fee a.1 * f a.1).sum

private lemma ceiling (X : Box) (y : ℚ) (hy : 0 ≤ y) :
    Routing.ceiling X (symm y) ≤ max |X.lo| |X.hi| * y := by
  have hl := abs_le.mp (le_max_left |X.lo| |X.hi|)
  have hh := abs_le.mp (le_max_right |X.lo| |X.hi|)
  simp only [Routing.ceiling,symm,mul_neg,← neg_mul,max_le_iff]
  exact ⟨⟨mul_le_mul_of_nonneg_right (neg_le.mp hl.1) hy,mul_le_mul_of_nonneg_right (neg_le.mp hh.1) hy⟩,
    mul_le_mul_of_nonneg_right hl.2 hy,mul_le_mul_of_nonneg_right hh.2 hy⟩

private lemma fee_nonneg (r : Row k) : 0 ≤ fee r := by cases r <;> norm_num [fee]

lemma bound {t : Table k} {G : Terms → Box} (h : chargeTest t G = true)
    (f : Row k → ℚ) (hf : ∀ i, 0 ≤ f i) :
    Routing.total t G (fun i => symm (f i)) ≤ price t f := by
  rw [Routing.total,div_le_iff₀ (by positivity),price]
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [chargeTest,List.all_cons,Bool.and_eq_true] at h
    simp only [List.map_cons,List.sum_cons,add_mul]
    apply add_le_add _ (ih h.2)
    have hh := of_decide_eq_true h.1
    have hz := fee_nonneg a.1
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero]
    refine max_le (by have := hf a.1; positivity) ?_
    exact (mul_le_mul_of_nonneg_left (ceiling _ _ (hf a.1)) (Nat.cast_nonneg _)).trans <| by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hh (hf a.1)).trans_eq (by ring)

end SphericalCovering.ChartEarly.Signed.DirectRows
