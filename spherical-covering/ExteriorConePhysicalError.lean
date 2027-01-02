module

public import ExteriorConeSourcePrice

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Slab Middle Set

variable {s : Strip} {R τ T x : ℝ} {z : Values}

def MassClose (s : Strip) (R τ x : ℝ) (z : Values) : Prop :=
  |poly z.W x - (poly z.M x + s.b.ap*(poly z.G x - 1.01*poly z.M x +
    s.b.beta*(R*((R^2-1)/(1-τ)-R*x*poly z.V x))))| ≤ 0.00001

private lemma mass_error {m g v : ℝ} (h : MassClose s R τ x z)
    (hr : |R| ≤ 3) (hx : |x| ≤ 4) (hm : |poly z.M x - m| ≤ 0.00000001)
    (hg : |poly z.G x - g| ≤ 0.0000001) (hv : |poly z.V x - v| ≤ 0.00000001) :
    |poly z.W x - (m + s.b.ap*(g - 1.01*m + s.b.beta*(R*((R^2-1)/(1-τ)-R*x*v))))| ≤
      0.0001 := by
  unfold MassClose at h
  have hp : |R^2*x*(poly z.V x - v)| ≤ 3^2*4*0.00000001 := by
    rw [abs_mul, abs_mul, abs_pow]
    gcongr
  rw [abs_le] at h hm hg hp ⊢
  cases s <;> norm_num [Strip.b] at h ⊢ <;> constructor <;> linarith only [h,hm,hg,hp]

private lemma principal_error {a b c d : ℝ} (ha : |a-b| ≤ ((0.001:ℚ):ℝ))
    (hc : |c-d| ≤ ((0.00024:ℚ):ℝ)) : |a-c-(b-d)| ≤ 0.0013 := by
  rw [show a-c-(b-d) = (a-b)-(c-d) by ring]
  exact (abs_sub _ _).trans ((add_le_add ha hc).trans (by norm_num))

private lemma aux_error {a b c d : ℝ} (ha : |a-b| ≤ (auxLimit s:ℝ)) (hc : |c-d| ≤ 0.00024) :
    |a + s.b.theta*c - (b + s.b.theta*d)| ≤ (auxFee s:ℝ) := by
  rw [abs_le] at ha hc ⊢
  cases s <;> norm_num [auxLimit,auxFee,Strip.b] at ha ⊢ <;> constructor <;> linarith

variable {f : FieldPack} {one radius : Field} {m : MomentPack} {t : Targets} {u : ℂ}
    {ℓ : ℝ} {H C B : ℕ → ℝ} {G M : ℝ → ℝ} {Q Y : ℕ → ℕ → ℝ → ℝ}

local notation "a₀" => (R-1/R)*T/(1-τ)

theorem Prices.source (h : Prices s f one radius m t) (p : Site u (xCoord s R) a₀ x T)
    (hf : f.Correct u (xCoord s R) (degree s) ℓ R τ H C B)
    (ho : one.Correct u (xCoord s R) 1) (hr : radius.Correct u (xCoord s R) R)
    (hm : m.Correct u a₀ (degree s) G M Q Y) (ht : t.Correct (degree s) u (xCoord s R) T z)
    (hw : MassClose s R τ x z) (side : Bool) :
    SourceError s side z R τ T x
      (eval (degree s) T (Contraction.U (degree s) ℓ R τ H G M Q Y))
      (eval (degree s) T (Contraction.Column (degree s) R C Q))
      (eval (degree s) T (Contraction.Auxiliary (degree s) R τ C B M Q Y))
      M (Q 1 0) (fun y => ℓ*G y) := by
  have hV := p.direct ht.V hr (hm.Q 0 (Nat.zero_le _) 0 le_rfl)
    (hm.diffQ 0 (Nat.zero_le _) 0 le_rfl) h.V
  have hM := p.direct ht.M ho hm.M hm.diffM h.M
  have hG := p.direct ht.G hf.L hm.G hm.diffG h.G
  have hD := p.direct ht.M ho hm.M hm.diffM h.D
  simp only [atOrder, one_mul] at hV hM hG hD
  constructor
  · have hU := p.estimate ht.U
      (fun k _ => Chunk.U_correct hf hm 2 k p.ha p.hx p.hne) h.U
    have hc := p.estimate ht.Column
      (fun k _ => Chunk.Column_correct hf hm 1 k p.ha p.hx p.hne) h.Column
    exact principal_error hU hc
  · have hy := p.estimate ht.Auxiliary
      (fun k _ => Chunk.Auxiliary_correct hf hm 1 k p.ha p.hx p.hne) h.Auxiliary
    have hc := p.estimate ht.Column
      (fun k _ => Chunk.Column_correct hf hm 0 k p.ha p.hx p.hne) h.value
    exact aux_error hy (hc.trans (by norm_num))
  · exact hV.trans (by norm_num)
  · cases side with
    | true => exact hM.trans (by norm_num [massFee])
    | false =>
      have hR : |R| ≤ 3 := by
        have hh := abs_le.mp p.hX
        cases s <;> norm_num [xCoord, abs_le] at hh ⊢ <;> constructor <;> linarith
      have hx : |x| ≤ 4 := by rw [abs_le]; constructor <;> linarith [p.hx.1,p.hx.2]
      exact (mass_error hw hR hx (hM.trans (by norm_num)) (hG.trans (by norm_num))
        (hV.trans (by norm_num))).trans (by norm_num [massFee])
  · exact hD.trans (by norm_num)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
