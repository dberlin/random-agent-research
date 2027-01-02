module

public import ChartHighRegularWindow
public import ChartHighWindowRowsQuartic

@[expose] public section
namespace SphericalCovering.ChartHighWindowRows
open ChartGaussian ChartGaussian.Moments ChartGaussian.Inversion ChartGaussian.TestData
open ChartMiddle ChartMiddle.Cost ChartMiddle.Regular ChartHighRegularWindow

/-- A common tangent at 15/2 suffices here, even after enclosing each
uncontracted sixth moment independently. -/
def decay15 : Box := ⟨55308437/10^11,55308438/10^11⟩

def slope (z : ℚ) := (15/2-2+(15/2+2)*z)/(15/2)^3

def offset (z : ℚ) := (z-1+15/2)/(15/2)^2+15/2*slope z

def P15 : Box := ⟨offset decay15.lo,offset decay15.hi⟩
def Q15 : Box := ⟨slope decay15.lo,slope decay15.hi⟩

def lead (f : Bool → Box) := sub (product P15 (f true)) (scale (1/2) (f false))

def cubic (b : Bounds) (p : Pattern) :=
  sub (product Q15 (b.cubes true p)) (scale (1/6) (b.cubes false p))

def row (b : Bounds) (R Y Z δ rad : ℚ) : Data :=
  ⟨R,Y,Z,δ,rad,15,lead b.E,lead b.L,ChartHighWindowRows.cubic b⟩

noncomputable section
variable {u : ℝ} {F : Base} {b : Bounds} {n : ℕ}

set_option maxHeartbeats 800000 in
private lemma tangent : At P15 (tangentP (15/2)) ∧ At Q15 (tangentQ (15/2)) := by
  have h := Real.exp_bound (x := -(1/2:ℝ)) (by norm_num) (show 0 < 15 by decide)
  have hl : 60653065971263/10^14 ≤ Real.exp (-(1/2)) ∧
      Real.exp (-(1/2)) ≤ 60653065971264/10^14 := by
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have ht := pow_le_pow_left₀ (by norm_num) hl.1 15
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le hl.2 15
  have eq : Real.exp (-(1/2))^15 = Real.exp (-(15/2)) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [eq] at ht hu
  have hlo : (decay15.lo:ℝ) ≤ Real.exp (-(15/2)) := le_trans (by norm_num [decay15]) ht
  have hhi : Real.exp (-(15/2)) ≤ (decay15.hi:ℝ) := hu.trans (by norm_num [decay15])
  obtain ⟨he,hq⟩ := tangent_values (a := (15/2:ℝ)) (by norm_num)
  rw [tangentP,he,hq]
  simp only [At,Box.real,Enclosure.Contains,P15,Q15,slope,offset]
  push_cast
  constructor <;> constructor <;> gcongr

lemma blocks (h : b.Enclosed n u F) (σ : Setoid (Slot 3)) :
    (Cost.select n (ChartHighWindowRows.cubic b) σ).Contains
      (tangentQ (15/2) * block (n := n) (regular F u true) σ -
        block (n := n) (regular F u false) σ / 6) := by
  unfold block
  split
  · next hσ =>
    let A := hσ.choose
    obtain ⟨p,hs,hp,he⟩ := to_pattern (powers A)
    have hsum : p.sum = 6 := by
      simpa [List.sum_ofFn,powers_sum,List.sum_replicate] using he.sum_eq.symm
    have hz := shape_of_perm hp he
    have ha : Setoid.ker A = σ := hσ.choose_spec
    have eq := select_compatible n (ChartHighWindowRows.cubic b) A p hs hp he
    rw [ha] at eq
    rw [eq]
    have hh := (ChartHighWindowRows.tangent.2.product (h.raw true _ p hs hz hsum)).sub
      ((h.raw false _ p hs hz hsum).scale (a := 1/6) (by norm_num))
    push_cast at hh
    rw [show ∀ z : ℝ, 1/6*z = z/6 from fun z => by ring] at hh
    exact hh
  · next hσ =>
    have he : ¬ ∃ p, represents n σ p := by
      rintro ⟨p,A,hA,_⟩; exact hσ ⟨A,hA⟩
    simp [Cost.select,he,Enclosure.Contains]

lemma checks (h : b.Enclosed n u F) (w : Fin 4 ↪ Fin n) (k : ℕ) (R Y Z δ rad U : ℚ) :
    RegularChecks F { ((row b R Y Z δ rad).choice w).input k δ with
      U := U, poly := quartic n U } u := by
  obtain ⟨he,hl⟩ := h.orbit true w
  obtain ⟨he',hl'⟩ := h.orbit false w
  have h₁ := (ChartHighWindowRows.tangent.1.product he).sub (he'.scale (a := 1/2) (by norm_num))
  have h₂ := (ChartHighWindowRows.tangent.1.product hl).sub (hl'.scale (a := 1/2) (by norm_num))
  push_cast at h₁ h₂
  rw [show ∀ z : ℝ, 1/2*z = z/2 from fun z => by ring] at h₁ h₂
  exact ⟨h₁,h₂,blocks h⟩

end
end SphericalCovering.ChartHighWindowRows
