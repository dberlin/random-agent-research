module

public import ExteriorCertified
public import ExteriorJetLift
public import ExteriorDefect

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.JetAssembly
open Real Finset Slope

/-! Numerical obligations for (C16) at fixed `n,K`. Only the three seed
pairs need differential equations. For all higher orders, the checker can
supply approximate values and independent transverse partials directly;
the weighted row tests are pointwise in the diagonal variable. -/

local notation "I₀" => Set.Icc (0:ℝ) 1
local notation "𝒞" => Jet5.C

structure Pair where
  p : ℝ → ℝ
  q : ℝ → ℝ

def Pair.jet (a : Pair) (z : ℝ) := Seed.jet a.p a.q z

structure Approx where
  M : Pair
  G : Pair
  Q : ℕ → Pair
  Y : ℕ → Pair

namespace Approx

variable (a : Approx)

def qJet (z : ℝ) (m : ℕ) := (a.Q m).jet z

def yJet (z : ℝ) (m : ℕ) := (a.Y m).jet z

/-- Eliminate `P` as an independent input: its identity is exact in the
truncated ring, including both derivative channels. -/
def pJet (r t z : ℝ) : ℕ → Jet5
  | 0 => a.M.jet z
  | m+1 => Jet5.T z * a.qJet z (m+1) + 𝒞 (r*t) * a.yJet z (m+1)

def yDefect (r t U z : ℝ) (k : ℕ) :=
  𝒞 (r*(1-t)) * (Jet5.yRow r t U z (a.pJet r t z) (a.qJet z) (a.yJet z) k - Jet5.T z ^ k)

def qDefect (r t U z : ℝ) (k : ℕ) :=
  𝒞 ((r*(1-t))^2) * (Jet5.qRow r t U z (a.pJet r t z) (a.qJet z) k -
    (𝒞 (r*t) - 𝒞 t * Jet5.X U z * Jet5.T z) * Jet5.T z ^ k)

def fj (s : Strip) (n : ℕ) (K z : ℝ) :=
  Jet5.FJ (√K) (1/n) z (L s n K) (guideJet s bias z) (a.G.jet z) (degree s)
    (H s n K) (C s n K) (a.pJet (√K) (1/n) z) (a.qJet z) (a.yJet z)

def b (s : Strip) (n : ℕ) (K z : ℝ) :=
  Jet5.Bstar (√K) (degree s) (C s n K) (B s n K) (a.pJet (√K) (1/n) z) (a.yJet z)

end Approx

structure Seeds (n : ℕ) (K : ℝ) (a : Approx) : Prop where
  m₀ : |a.M.p 0 - Seed.center C14.coeff₀ (1/n)| ≤ 1/10^21
  n₀ : |(a.Q 1).p 0 - Seed.center C14.coeff₁ (1/n)| ≤ 1/10^21
  g₀ : |a.G.p 0 - 1| ≤ 1/10^21
  mass : Seed.Defects (1/n) (Axis.speed n K) (1-1/(n:ℝ)) 1 a.M.p a.M.q
  retained : Seed.Defects (1/n) (Axis.speed n K) 1 1 (a.Q 1).p (a.Q 1).q
  guide : Seed.Defects (1/n) (Axis.speed n K) (1-1/(n:ℝ)) 0 a.G.p a.G.q

structure Rows (d : ℕ) (r t U z : ℝ) (a : Approx) : Prop where
  y : ∀ k ≤ d, (a.yDefect r t U z k).norm ≤ 1/10^21
  q : ∀ k < d, (a.qDefect r t U z k).norm ≤ 1/10^21

/-- Bounds for the approximate signed outputs, with all seven arithmetic
allowances charged before comparison with the strip constants. -/
structure Charges (s : Strip) (f b : Jet5) : Prop where
  first : |f.val| + 4/10^15 ≤ (row s).n₁*pico
  dFirst : |f.dT| + 4/10^13 ≤ (row s).d₁*pico
  ddFirst : |f.dTT| + 8/10^11 ≤ (row s).dd₁*pico
  second : |f.dx| + 4/10^13 ≤ (row s).n₂*pico
  dSecond : |f.dTx| + 4/10^11 ≤ (row s).d₂*pico
  third : |b.val| + 4/10^15 ≤ (row s).n₃*pico
  dThird : |b.dT| + 4/10^13 ≤ (row s).d₃*pico

variable {s : Strip} {n : ℕ} {K z : ℝ} {a : Approx}

lemma normalization (hs : s.Covers n K) : centerPrice s n K*(2*angularM n 0) = L s n K := by
  have hp := angularM_zero_pos (show 1 < n by exact_mod_cast (show 1 < (n:ℝ) by linarith [hs.1]))
  exact div_mul_cancel₀ _ (by positivity)

lemma guide_bound (hs : s.Covers n K) (hz : z ∈ I₀) :
    |L s n K| + (guideJet s bias z).norm ≤ 400 := by
  have hl := (L_bound hs).trans (mass_le s)
  have ht := (jet_domain hs hz).norm_T
  have hb : |(bias:ℝ)| ≤ 1 := by norm_num [bias_exact]
  have hv : |(row s).ζ| ≤ 1 := by cases s <;> norm_num [row]
  have hd : (Jet5.T z - 𝒞 (row s).ζ).norm ≤ 2.01 := by
    apply (Jet5.norm_sub _ _).trans
    rw [Jet5.norm_C]
    linarith
  have hsq : ((Jet5.T z - 𝒞 (row s).ζ)^2).norm ≤ 2.01*2.01 := by
    rw [sq]
    exact (Jet5.norm_mul _ _).trans (mul_le_mul hd hd (Jet5.norm_nonneg _) (by norm_num))
  unfold guideJet
  apply (add_le_add hl (Jet5.norm_add _ _)).trans
  rw [Jet5.norm_C_mul,show (1:Jet5).norm = 1 by simp [Jet5.norm]]
  exact (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul hb hsq
    (Jet5.norm_nonneg _) (by norm_num)))).trans (by norm_num)

private lemma y_sub (r t U z : ℝ) (P Q Y p q y : ℕ → Jet5) (k : ℕ) :
    Jet5.yRow r t U z (P-p) (Q-q) (Y-y) k =
      Jet5.yRow r t U z P Q Y k - Jet5.yRow r t U z p q y k := by
  simp only [Jet5.yRow,Pi.sub_apply]
  ring

private lemma q_sub (r t U z : ℝ) (P Q p q : ℕ → Jet5) (k : ℕ) :
    Jet5.qRow r t U z (P-p) (Q-q) k = Jet5.qRow r t U z P Q k - Jet5.qRow r t U z p q k := by
  simp only [Jet5.qRow,Pi.sub_apply]
  ring

private lemma reverse_error (x y b : Jet5) : (b*(x-y)).norm = (b*(y-x)).norm := by
  have hn (v : Jet5) : (-v).norm = v.norm := by simp [Jet5.norm]
  rw [show b*(x-y) = -(b*(y-x)) by ring,hn]

theorem defects (hs : s.Covers n K) (ha : Seeds n K a) (hz : z ∈ I₀)
    (hr : Rows (degree s) (√K) (1/n) (Axis.speed n K) z a) :
    Jet5.Defects (degree s) (√K) (1/n) (Axis.speed n K) z (Pjet n K z - a.pJet (√K) (1/n) z)
      (Qjet n K z - a.qJet z) (Yjet n K z - a.yJet z) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hx := (axis_band hs hz).2
  constructor
  · exact degree_le s
  · rw [Pi.sub_apply,Pjet_zero]
    exact Seed.mass hs ha.m₀ ha.mass hz
  · rw [Pi.sub_apply,Qjet_one]
    exact Seed.retained hs ha.n₀ ha.retained hz
  · intro k _
    simp only [Pi.sub_apply,Pjet_succ hn hx,Approx.pJet]
    ring
  · intro k hk
    rw [y_sub,Yjet_row hn hx,reverse_error]
    exact hr.y k hk
  · intro k hk
    rw [q_sub,Qjet_row hn hx,reverse_error]
    exact hr.q k hk

def exactF (s : Strip) (n : ℕ) (K z : ℝ) :=
  fjJet s n K (centerPrice s n K) bias (degree s) (H s n K) (C s n K) z

def exactB (s : Strip) (n : ℕ) (K z : ℝ) := bJet n K (degree s) (C s n K) (B s n K) z

theorem output_error (hs : s.Covers n K) (ha : Seeds n K a) (hz : z ∈ I₀)
    (hr : Rows (degree s) (√K) (1/n) (Axis.speed n K) z a) :
    (exactF s n K z - a.fj s n K z).norm ≤ 4/10^15 ∧
    (exactB s n K z - a.b s n K z).norm ≤ 4/10^15 := by
  have hg : (Gjet n K z - a.G.jet z).norm ≤ 1/10^18 := Seed.G hs ha.g₀ ha.guide hz
  unfold exactF fjJet Approx.fj exactB bJet Approx.b
  rw [normalization hs,Jet5.FJ_sub,Jet5.Bstar_sub]
  exact (defects hs ha hz hr).output (jet_domain hs hz) le_rfl (guide_bound hs hz) hg
    ((H_bound hs).trans (mass_le s)) ((C_bound hs).trans (mass_le s)) ((B_bound hs).trans (mass_le s))

private lemma charge {x y e b : ℝ} (he : |x-y| ≤ e) (hy : |y|+e ≤ b) : |x| ≤ b := by
  linarith only [abs_sub_abs_le_abs_sub x y,he,hy]

/-- Scalar ODE defects, two cleared mixed recurrences, and the seven signed
output charges suffice for the actual field data in `ExteriorCertified`. -/
theorem bounds (hs : s.Covers n K) (ha : Seeds n K a)
    (hr : ∀ z ∈ I₀, Rows (degree s) (√K) (1/n) (Axis.speed n K) z a)
    (hc : ∀ z ∈ I₀, Charges s (a.fj s n K z) (a.b s n K z)) : Bounds s n K := by
  have he (z) (hz : z ∈ I₀) := Jet5.components (output_error hs ha hz (hr z hz))
  suffices h : Two (Diagonal.first s n K (centerPrice s n K) bias (degree s) (H s n K) (C s n K))
      ((row s).n₁*pico) ((row s).d₁*pico) ((row s).dd₁*pico) ∧
      One (Diagonal.secondAt s n K (centerPrice s n K) bias (degree s) (H s n K) (C s n K))
        ((row s).n₂*pico) ((row s).d₂*pico) ∧
      One (Diagonal.thirdAt n K (degree s) (C s n K) (B s n K)) ((row s).n₃*pico) ((row s).d₃*pico) from
    ⟨h.1,h.2.1,h.2.2⟩
  apply jetBounds hs
  · intro z hz
    obtain ⟨e₁,e₂,e₃,_⟩ := he z hz
    exact ⟨charge e₁ (hc z hz).first, charge e₂ (hc z hz).dFirst, charge e₃ (hc z hz).ddFirst⟩
  · intro z hz
    obtain ⟨_,_,_,e₁,e₂,_⟩ := he z hz
    exact ⟨charge e₁ (hc z hz).second,charge e₂ (hc z hz).dSecond⟩
  intro z hz
  obtain ⟨_,_,_,_,_,e₁,e₂⟩ := he z hz
  exact ⟨charge e₁ (hc z hz).third,charge e₂ (hc z hz).dThird⟩

end SphericalCovering.AngularLoss.Exterior.C16.JetAssembly
