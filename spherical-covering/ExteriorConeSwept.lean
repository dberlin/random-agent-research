module

public import ExteriorConeSweepPrice
public import ExteriorConeBandFinish

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Backward

structure SweepTables where
  U : Table
  Column : Table
  Auxiliary : Table
  M : Table
  bU : Table
  eU : Table
  bColumn : Table
  bAux : Table
  bM : Table
  A : Table
  J : Table
  D : Table
  V : Table
  W : Table
  G : Table

structure Valid (b : SweepTables) : Prop where
  validU : b.U.valid = true
  validColumn : b.Column.valid = true
  validAuxiliary : b.Auxiliary.valid = true
  validM : b.M.valid = true
  validbU : b.bU.valid = true
  valideU : b.eU.valid = true
  validbColumn : b.bColumn.valid = true
  validbAux : b.bAux.valid = true
  validbM : b.bM.valid = true
  validA : b.A.valid = true
  validJ : b.J.valid = true
  validD : b.D.valid = true
  validV : b.V.valid = true
  validW : b.W.valid = true
  validG : b.G.valid = true
  sizebU : b.bU.length = 31
  sizeeU : b.eU.length = 31
  sizebColumn : b.bColumn.length = 31
  sizebAux : b.bAux.length = 31
  sizebM : b.bM.length = 31

structure Values where
  U : ℕ → ℂ
  Column : ℕ → ℂ
  Auxiliary : ℕ → ℂ
  M : ℕ → ℂ
  bU : ℕ → ℂ
  eU : ℕ → ℂ
  bColumn : ℕ → ℂ
  bAux : ℕ → ℂ
  bM : ℕ → ℂ
  A : ℕ → ℂ
  J : ℕ → ℂ
  D : ℕ → ℂ
  V : ℕ → ℂ
  W : ℕ → ℂ
  G : ℕ → ℂ

structure Reads (b : SweepTables) (u v : ℂ) (X : ℝ) (z : Values) : Prop where
  U : Decodes u v X b.U z.U
  Column : Decodes u v X b.Column z.Column
  Auxiliary : Decodes u v X b.Auxiliary z.Auxiliary
  M : Decodes u v X b.M z.M
  bU : Decodes u v X b.bU z.bU
  eU : Decodes u v X b.eU z.eU
  bColumn : Decodes u v X b.bColumn z.bColumn
  bAux : Decodes u v X b.bAux z.bAux
  bM : Decodes u v X b.bM z.bM
  A : Decodes u v X b.A z.A
  J : Decodes u v X b.J z.J
  D : Decodes u v X b.D z.D
  V : Decodes u v X b.V z.V
  W : Decodes u v X b.W z.W
  G : Decodes u v X b.G z.G

def SweepTables.priceA (b : SweepTables) (s : Strip) :=
  SweepPrice.A s b.U b.bU b.eU b.Column b.bColumn + Finish.error b.A (Finish.A b.eU b.bColumn)

def SweepTables.priceJ (b : SweepTables) (s : Strip) :=
  SweepPrice.first s b.Auxiliary b.bAux + Finish.error b.J (Finish.J s b.bAux b.Column)

def SweepTables.priceD (b : SweepTables) (s : Strip) :=
  SweepPrice.first s b.M b.bM + Finish.error b.D (Finish.D b.bM)

variable {b : SweepTables} {u v : ℂ}

theorem Valid.reads (hb : Valid b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (X : ℝ) :
    ∃ z, Reads b u v X z := by
  obtain ⟨U,hU⟩ := Table.decode hu hv X hb.validU
  obtain ⟨Column,hColumn⟩ := Table.decode hu hv X hb.validColumn
  obtain ⟨Auxiliary,hAuxiliary⟩ := Table.decode hu hv X hb.validAuxiliary
  obtain ⟨M,hM⟩ := Table.decode hu hv X hb.validM
  obtain ⟨bU,hbU⟩ := Table.decode hu hv X hb.validbU
  obtain ⟨eU,heU⟩ := Table.decode hu hv X hb.valideU
  obtain ⟨bColumn,hbColumn⟩ := Table.decode hu hv X hb.validbColumn
  obtain ⟨bAux,hbAux⟩ := Table.decode hu hv X hb.validbAux
  obtain ⟨bM,hbM⟩ := Table.decode hu hv X hb.validbM
  obtain ⟨A,hA⟩ := Table.decode hu hv X hb.validA
  obtain ⟨J,hJ⟩ := Table.decode hu hv X hb.validJ
  obtain ⟨D,hD⟩ := Table.decode hu hv X hb.validD
  obtain ⟨V,hV⟩ := Table.decode hu hv X hb.validV
  obtain ⟨W,hW⟩ := Table.decode hu hv X hb.validW
  obtain ⟨G,hG⟩ := Table.decode hu hv X hb.validG
  exact ⟨⟨U,Column,Auxiliary,M,bU,eU,bColumn,bAux,bM,A,J,D,V,W,G⟩,
    hU,hColumn,hAuxiliary,hM,hbU,heU,hbColumn,hbAux,hbM,hA,hJ,hD,hV,hW,hG⟩

private lemma combine {y m t : ℝ} {q r : ℚ} (h : |y-m| ≤ (r:ℝ)) (k : |m-t| ≤ (q:ℝ)) :
    |y-t| ≤ ((q+r:ℚ):ℝ) := by
  rw [Rat.cast_add, add_comm]
  exact (abs_sub_le y m t).trans (add_le_add h k)

namespace Reads
variable {s : Strip} {R τ T x : ℝ} {z : Values}
    (h : Reads b u v (xCoord s R) z) (H : Sweep.Point R τ T x (Middle.low s * (40/41)))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ))
    (hr : |xCoord s R| ≤ 1) (hb : Valid b)
include h H hu hv he ht hr hb
local notation "axis" => (R-1/R)*T/(1-τ)

theorem A_error :
    |poly z.A x - (diffAt axis (diffAt axis (poly z.U)) x - diffAt axis (poly z.Column) x)| ≤
      (b.priceA s:ℝ) :=
  combine (Finish.approx_A h.A hu hv hr H.hx h.eU h.bColumn)
    (SweepPrice.A_error H hu hv he ht hr h.U h.bU h.eU h.Column h.bColumn
      hb.sizebU hb.sizeeU hb.sizebColumn)

theorem J_error :
    |poly z.J x - (diffAt axis (poly z.Auxiliary) x + s.b.theta * poly z.Column x)| ≤
      (b.priceJ s:ℝ) :=
  combine (Finish.approx_J h.J hu hv hr H.hx s h.bAux h.Column)
    (SweepPrice.J_error H hu hv he ht hr h.Auxiliary h.bAux hb.sizebAux z.Column s.b.theta)

theorem D_error : |poly z.D x - diffAt axis (poly z.M) x| ≤ (b.priceD s:ℝ) :=
  combine (Finish.approx_D h.D hu hv hr H.hx h.bM)
    (SweepPrice.D_error H hu hv he ht hr h.M h.bM hb.sizebM)

end Reads
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
