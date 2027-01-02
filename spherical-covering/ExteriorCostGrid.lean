module

public import ExteriorCostRing
public import ExteriorFieldCost

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open Real

namespace Grid

def abscissa (s : Strip) : Jet :=
  let r := Roots.Table.row s
  (Jet.x.scale (r.r-r.l) + Jet.const (r.l+r.r)).ratio 1 2000

def reciprocal : Jet := (Jet.y + 1).ratio 1 82

noncomputable def X (s : Strip) (x : ℝ) :=
  let r := Roots.Table.row s
  (2000*x-(r.l+r.r))/(r.r-r.l : ℝ)

noncomputable def Y (τ : ℝ) := 82*τ-1

def radius (t χ a : Jet) (z : ℤ) : Jet :=
  (1 - (1-t)*χ*(a.inflate 1)).invSqrt z 3

def centerJet (r a : Jet) (z : ℤ) : Jet := (r*a.inflate 1).inv z 1

variable {s : Strip} {τ x w u v ν : ℝ}

lemma domain (h : Cell s τ x w u v ν) : |X s x| ≤ 1 ∧ |Y τ| ≤ 1 := by
  refine ⟨?_,?_⟩
  · have hx := h.abscissa
    cases s <;> norm_num [X, Roots.Table.row, Set.mem_Ico, abs_le] at hx ⊢ <;>
      constructor <;> linarith
  · exact abs_le.mpr ⟨by unfold Y; linarith [h.inv_dim.1],by unfold Y; linarith [h.inv_dim.2]⟩

lemma holds_x (s : Strip) (x τ : ℝ) : Jet.Holds (X s x) (Y τ) (abscissa s) x := by
  let r := Roots.Table.row s
  have h := ((Jet.Holds.x (X := X s x) (Y := Y τ)).scale (r.r-r.l) |>.add
    (Jet.Holds.const (r.l+r.r))).ratio 1 (by decide : 0 < 2000)
  convert h using 1
  · rfl
  cases s <;> norm_num [r,X,Roots.Table.row] <;> ring

lemma holds_t (s : Strip) (x τ : ℝ) : Jet.Holds (X s x) (Y τ) reciprocal τ := by
  have h := ((Jet.Holds.y (X := X s x) (Y := Y τ)).add Jet.Holds.one).ratio 1 (by decide : 0 < 82)
  convert h using 1
  · rfl
  unfold Y; push_cast; ring

variable {A B : ℝ} {t χ a : Jet}

lemma holds_retained (h : Cell s τ x w u v ν)
    (ha : Jet.Holds A B a (approxM τ u v x 1 0)) : Jet.Holds A B (a.inflate 1) ν :=
  ha.inflate (h.retained.trans (by norm_num [Jet.unit]))

lemma holds_radius (h : Cell s τ x w u v ν) (ht : Jet.Holds A B t τ) (hx : Jet.Holds A B χ x)
    (ha : Jet.Holds A B a (approxM τ u v x 1 0)) {z : ℤ} (hz : 0 ≤ (Jet.source z).lower) :
    Jet.Holds A B (radius t χ a z) (√(scaleSq τ x ν)) := by
  have hl : 0 < scaleSq τ x ν := lt_of_lt_of_le (by cases s <;> norm_num [Strip.b]) h.strip.1
  have hu : scaleSq τ x ν ≤ (3:ℝ)^2 := le_trans h.strip.2 (by cases s <;> norm_num [Strip.b])
  have hd : 0 < 1-(1-τ)*x*ν := one_div_pos.mp hl
  have hh := Jet.Holds.one.sub (((Jet.Holds.one.sub ht).mul hx).mul (holds_retained h ha))
  exact hh.invSqrt z hd (by exact_mod_cast (Real.sqrt_le_iff.mpr ⟨by norm_num,hu⟩ : √(scaleSq τ x ν) ≤ 3)) hz

lemma holds_center (h : Cell s τ x w u v ν) {r : Jet}
    (hr : Jet.Holds A B r (√(scaleSq τ x ν))) (ha : Jet.Holds A B a (approxM τ u v x 1 0)) (z : ℤ) :
    Jet.Holds A B (centerJet r a z) (center τ x ν) := by
  have hl : 0 < center τ x ν := lt_of_lt_of_le (by cases s <;> norm_num [Slope.row]) h.reference.1
  have hu : center τ x ν ≤ 1 := le_trans h.reference.2 (by cases s <;> norm_num [Slope.row])
  have hn : 0 < √(scaleSq τ x ν)*ν := one_div_pos.mp hl
  exact (hr.mul (holds_retained h ha)).inv z hn.ne' (by
    change |center τ x ν| ≤ ((1:ℕ):ℝ)
    rw [abs_of_pos hl,Nat.cast_one]; exact hu)

end Grid
end SphericalCovering.AngularLoss.Exterior.FieldCost
