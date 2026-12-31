module

public import ExactComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.AntiDiagonal

def outer : Promise (Cube Bool) := fun z => if z true = z false then none else some (z true)

def gate : Promise (Cube Bool) := fun x => some (!(x true && x false))

def pair (a b : Bool) : Cube Bool := fun i => if i then a else b

private lemma affine {p : Cube Bool → ℝ} {d : ℕ} (h : Deg (ordinary Bool).coord d p) (hd : d < 2) :
    p (pair true true) + p (pair false false) = p (pair true false) + p (pair false true) := by
  induction h with
  | const => rfl
  | var i => cases i <;> norm_num [Bits.coord,ordinary,bit,pair,sgn]
  | add _ _ ih jh => linarith only [ih hd,jh hd]
  | @mul a b p q hp hq ih jh =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨c,hc⟩ := hp.zero_const
      simp only [hc,← mul_add,jh (by omega)]
    · have hb : b = 0 := by omega
      subst b
      obtain ⟨c,hc⟩ := hq.zero_const
      simp only [hc,← add_mul,ih (by omega)]
  | mono _ le ih => exact ih (le.trans_lt hd)

theorem gate_degree : udeg (ordinary Bool) gate (1/3) = 2 := by
  apply le_antisymm
  · simpa using udeg_le (close_label (ordinary Bool) gate (by norm_num : (0:ℝ) ≤ 1/3))
  · by_contra! small
    obtain ⟨p,hp,approx⟩ := udeg_spec (ordinary Bool) gate (by norm_num : (0:ℝ) ≤ 1/3)
    have h₁ := abs_le.mp (approx (pair true true) false rfl)
    have h₂ := abs_le.mp (approx (pair false false) true rfl)
    have h₃ := abs_le.mp (approx (pair true false) true rfl)
    have h₄ := abs_le.mp (approx (pair false true) true rfl)
    norm_num [sgn] at h₁ h₂ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄,affine hp small]

abbrev input := blocks (fun _ : Bool => Bool)

def task := composition outer (fun _ => gate)

lemma value (x : Bool → Cube Bool) : task x = outer (fun i => !(x i true && x i false)) :=
  Spectral.complete_value outer (g := fun _ => gate) (x := x) (z := fun i => !(x i true && x i false))
    (fun _ => rfl)

lemma nonconstant : Nonconstant task := by
  intro b
  refine ⟨fun i _ => if i then !b else b,?_⟩
  rw [value]
  cases b <;> rfl

private lemma row (a b c d w : Bool)
    (h : outer (pair (!(a && b)) (!(c && d))) = some w) :
    |(sgn c+sgn d-(sgn a+sgn b))/3-sgn w| = 1/3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [outer,pair] at h <;>
    subst w <;> norm_num [sgn]

theorem composed_degree : udeg input task (1/3) = 1 := by
  apply le_antisymm _ (udeg_pos nonconstant (by norm_num) (by norm_num))
  let sum (i : Bool) (x : Bool → Cube Bool) := sgn (x i true)+sgn (x i false)
  have lin (i) : Deg input.coord 1 (sum i) :=
    (Deg.var (x := input.coord) ⟨i,true⟩).add (Deg.var (x := input.coord) ⟨i,false⟩)
  refine udeg_le (p := fun x => (sum false x-sum true x)/3) ⟨((lin false).sub (lin true)).div 3,?_⟩
  intro x w hx
  rw [value] at hx
  exact (row (x true true) (x true false) (x false true) (x false false) w hx).le

/-- Proposition 14(2): the coefficient on the unboosted inner degree
    cannot be one, even with a total two-bit inner function. -/
theorem strict_drop : Nonconstant outer ∧ Nonconstant gate ∧
    udeg input (composition outer (fun _ => gate)) (1/3) < udeg (ordinary Bool) gate (1/3) := by
  refine ⟨fun b => ⟨pair b (!b),?_⟩,fun b => ⟨fun _ => !b,?_⟩,?_⟩
  · cases b <;> rfl
  · cases b <;> rfl
  · rw [gate_degree]
    exact composed_degree.trans_lt (by decide)

end PartialComposition.Unbounded.AntiDiagonal
