module

public import ExteriorCostContract
public import ExteriorCostRing

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost.Jet
open C16 Real Finset

/-! Keep the geometric correction, the power coefficients, and the six
low modes signed. Only after contracting the power index do we take
absolute bounds for the remaining modes. -/

def line (n : ℕ) (f : ℕ → Jet) : ℕ → Jet :=
  let a := (List.range n).map f
  fun i => a[i]?.getD 0

private theorem line_eq {i n : ℕ} (f : ℕ → Jet) (hi : i < n) : line n f i = f i := by
  simp [line,hi]

def geomJet (p : ℕ → Jet) :=
  (sum 27 fun k => sum (k+1) fun l =>
    (p l).ratio ((-2:ℤ)^l * k.choose l) (3^k)).ratio (-2) 3

def steps (p : ℕ → Jet) (odd : Jet) : ℕ → Jet
  | 0 => 0
  | 1 => odd
  | i+2 => steps p odd i - p i

def dividedJet (z : Jet) (M : ℕ → ℕ → Jet) (b : ℕ) : ℕ → Jet :=
  let p := line 27 fun i => (z.scale 2)*M (i+3) (b+1) + M (i+3) (b+2)
  steps p (geomJet p)

def powers (p : Jet) : ℕ → Jet
  | 0 => 1
  | i+1 => powers p i * p

def pieceJet (r : Jet) (tp rp : ℕ → Jet) (M : ℕ → ℕ → Jet)
    (d : ℕ → Jet) (i b : ℕ) :=
  tp i * d i + sum i fun l =>
    ((tp (i-(l+1))).scale (i.choose (l+1)) * rp l * r) * M (i+1) (l+1+b)

/-- Share powers and the two geometric sums across all power coefficients. -/
def aJet (r t T z : Jet) (M : ℕ → ℕ → Jet) : ℕ → Jet :=
  let piece := pieceJet r (line 25 (powers T)) (line 25 (powers (r*t))) M
  let d₀ := dividedJet z M 0
  let d₁ := dividedJet z M 1
  let factor := (1-t)*r
  fun i => T * piece d₀ i 0 - factor * piece d₁ i 1

def bJet (s : Strip) (a : ℕ → Jet) (i j : ℕ) :=
  sum (degree s+1) fun k => (a k).ratio (Binary.scaled (literal s i j (1+k))) Binary.scale

def contractedJet (s : Strip) (r t T z : Jet) (M : ℕ → ℕ → Jet) :=
  bJet s (line (degree s+1) (aJet r t T z M))

def radial (s : Strip) (r : Jet) := match s with
  | .first => (r-1).ratio 400 83 - 1
  | .second => (r.scale 200 - const 282).ratio 1 59 - 1
  | .third => (r.scale 100 - const 200).ratio 2 45 - 1

def temporal (s : Strip) (t : Jet) :=
  t.scale (match s with | .first | .second => 60 | .third => 70) - 1

def reserve : Strip → ℤ
  | .first => 29 | .second => 98 | .third => 158

def chebJet (p : Jet) : ℕ → Jet
  | 0 => 1
  | 1 => p
  | i+2 => p.scale 2 * chebJet p (i+1) - chebJet p i

def lowJet (s : Strip) (r t m : Jet) (b : ℕ → ℕ → Jet) :=
  m.ratio (reserve s) 1000 +
    (sum 3 fun i => sum 2 fun j => b i j * chebJet (radial s r) i * chebJet (temporal s t) j) -
    (1 : Jet).ratio 1 (10^9)

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

def highBudget (s : Strip) (b : ℕ → ℕ → Jet) :=
  total (nr s) fun i => total (nt s) fun j => if 3 ≤ i ∨ 2 ≤ j then (b i j).bound else 0

def check (s : Strip) (r t T z : Jet) (M : ℕ → ℕ → Jet) : Bool :=
  let b := contractedJet s r t T z M
  decide ((highBudget s b : ℤ) ≤ (lowJet s r t (M 0 0) b).lower)

noncomputable section
variable {s : Strip} {X Y ρ τ c χ u v ν : ℝ} {r t T z : Jet} {M : ℕ → ℕ → Jet} {N : Moments}

private theorem geom_holds {p : ℕ → Jet} {q : ℕ → ℝ}
    (hp : ∀ i < 27, Holds X Y (p i) (q i)) :
    Holds X Y (geomJet p) (-(2/3) * ∑ k ∈ range 27, ∑ l ∈ range (k+1), weight k l * q l) := by
  have h : Holds X Y (sum 27 fun k => sum (k+1) fun l =>
      (p l).ratio ((-2:ℤ)^l * k.choose l) (3^k))
      (∑ k ∈ range 27, ∑ l ∈ range (k+1), weight k l * q l) := by
    refine Holds.sum _ fun k hk => Holds.sum _ fun l hl => ?_
    have e := (hp l (by omega)).ratio ((-2:ℤ)^l * k.choose l) (show 0 < 3^k by positivity)
    rw [weight,div_mul_eq_mul_div]
    push_cast at e
    exact e
  unfold geomJet
  convert h.ratio (-2) (show 0 < 3 by decide) using 1
  push_cast
  ring

theorem divided_holds (hz : Holds X Y z χ)
    (hM : ∀ m ≤ 29, ∀ j ≤ m, Holds X Y (M m j) (N m j)) {b i : ℕ} (hb : b ≤ 1) (hi : i ≤ 24) :
    Holds X Y (dividedJet z M b i) (divided χ N b i) := by
  let p := line 27 fun l => z.scale 2 * M (l+3) (b+1) + M (l+3) (b+2)
  have hp (l : ℕ) (hl : l < 27) : Holds X Y (p l) (pair χ N l b) := by
    dsimp only [p]
    rw [line_eq _ hl]
    have h := hz.scale 2
    push_cast at h
    exact (h.mul (hM _ (by omega : l+3 ≤ 29) (b+1) (by omega))).add
      (hM _ (by omega) (b+2) (by omega))
  change Holds X Y (steps p (geomJet p) i) _
  induction i using Nat.twoStepInduction with
  | zero => rw [steps,divided]; exact Holds.zero
  | one => rw [steps,divided]; exact geom_holds hp
  | more i ih _ =>
    rw [steps,divided]
    exact (ih (by omega)).sub (hp i (by omega))

private theorem powers_holds {p : Jet} {a : ℝ} (h : Holds X Y p a) {i : ℕ} (hi : i < 25) :
    Holds X Y (line 25 (powers p) i) (a^i) := by
  rw [line_eq _ hi]
  clear hi
  induction i with
  | zero => rw [powers,pow_zero]; exact Holds.one
  | succ i ih => rw [powers,pow_succ]; exact ih.mul h

private theorem piece_holds (hr : Holds X Y r ρ) (ht : Holds X Y t τ) (hT : Holds X Y T c)
    (hz : Holds X Y z χ) (hM : ∀ m ≤ 29, ∀ j ≤ m, Holds X Y (M m j) (N m j))
    {i b : ℕ} (hi : i ≤ 24) (hb : b ≤ 1) :
    Holds X Y (pieceJet r (line 25 (powers T)) (line 25 (powers (r*t))) M (dividedJet z M b) i b)
      (piece ρ τ c N (divided χ N) i b) := by
  unfold pieceJet piece
  refine ((powers_holds hT (by omega : i < 25)).mul (divided_holds hz hM hb hi)).add
    (Holds.sum _ fun l hl => ?_)
  have h := (powers_holds hT (by omega : i-(l+1) < 25)).scale (i.choose (l+1))
  push_cast at h
  exact ((h.mul (powers_holds (hr.mul ht) (by omega : l < 25))).mul hr).mul
    (hM (i+1) (by omega) (l+1+b) (by omega))

theorem a_holds (hr : Holds X Y r ρ) (ht : Holds X Y t τ) (hT : Holds X Y T c)
    (hz : Holds X Y z χ) (hM : ∀ m ≤ 29, ∀ j ≤ m, Holds X Y (M m j) (N m j))
    {i : ℕ} (hi : i ≤ 24) : Holds X Y (aJet r t T z M i) (A ρ τ c N (divided χ N) i) := by
  exact (hT.mul (piece_holds hr ht hT hz hM hi (by decide : 0 ≤ 1))).sub
    (((Holds.one.sub ht).mul hr).mul (piece_holds hr ht hT hz hM hi le_rfl))

theorem b_holds {a : ℕ → Jet} {f : ℕ → ℝ} (ha : ∀ k ≤ degree s, Holds X Y (a k) (f k))
    {i j : ℕ} (hi : i < nr s) (hj : j < nt s) : Holds X Y (bJet s a i j) (B s f i j) := by
  unfold bJet B
  refine Holds.sum _ fun k hk => ?_
  rw [weight_dyadic hi hj (show 1+k < C16.width s by unfold C16.width; omega)]
  push_cast
  rw [div_mul_eq_mul_div]
  exact (ha k (by omega)).ratio _ (show 0 < Binary.scale by decide)

theorem contracted_holds (hr : Holds X Y r (√(scaleSq τ χ ν))) (ht : Holds X Y t τ)
    (hT : Holds X Y T (center τ χ ν)) (hz : Holds X Y z χ)
    (hM : ∀ m ≤ 29, ∀ j ≤ m, Holds X Y (M m j) (approxM τ u v χ m j))
    {i j : ℕ} (hi : i < nr s) (hj : j < nt s) :
    Holds X Y (contractedJet s r t T z M i j) (contracted s τ χ u v ν i j) := by
  refine b_holds (fun k hk => ?_) hi hj
  rw [line_eq _ (Nat.lt_succ_of_le hk)]
  exact a_holds hr ht hT hz hM (hk.trans (by cases s <;> decide))

private theorem radial_holds (s : Strip) (hr : Holds X Y r ρ) :
    Holds X Y (radial s r) (xCoord s ρ) := by
  cases s with
  | first =>
    have h := ((hr.sub Holds.one).ratio 400 (show 0 < 83 by decide)).sub Holds.one
    push_cast at h
    exact h
  | second =>
    have h := (((hr.scale 200).sub (Holds.const 282)).ratio 1 (show 0 < 59 by decide)).sub Holds.one
    simp only [Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat,one_mul] at h
    exact h
  | third =>
    have h := (((hr.scale 100).sub (Holds.const 200)).ratio 2 (show 0 < 45 by decide)).sub Holds.one
    push_cast at h
    exact h

private theorem temporal_holds (s : Strip) (ht : Holds X Y t τ) :
    Holds X Y (temporal s t) (yCoord s τ) := by
  have h (n : ℤ) := (ht.scale n).sub Holds.one
  cases s <;> first | exact_mod_cast h 60 | exact_mod_cast h 70

private theorem cheb_holds {p : Jet} {a : ℝ} (h : Holds X Y p a) (i : ℕ) :
    Holds X Y (chebJet p i) (cheb a i) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [chebJet,cheb]; exact Holds.one
  | one => rw [chebJet,cheb]; exact h
  | more i ih₀ ih₁ =>
    rw [chebJet,cheb]
    have e := h.scale 2
    push_cast at e
    exact (e.mul ih₁).sub ih₀

theorem low_holds (s : Strip) (hr : Holds X Y r (√(scaleSq τ χ ν))) (ht : Holds X Y t τ)
    (hT : Holds X Y T (center τ χ ν)) (hz : Holds X Y z χ)
    (hM : ∀ m ≤ 29, ∀ j ≤ m, Holds X Y (M m j) (approxM τ u v χ m j)) :
    Holds X Y (lowJet s r t (M 0 0) (contractedJet s r t T z M)) (lowTarget s τ χ u v ν) := by
  have hm := (hM 0 (by decide) 0 le_rfl).ratio (reserve s) (show 0 < 1000 by decide)
  have he (a : ℝ) : (reserve s:ℝ)*a/(1000:ℕ) = (s.b.delta-0.001)*a := by
    cases s <;> norm_num [reserve,Strip.b] <;> ring
  rw [he] at hm
  have h₁ := (Holds.one (X := X) (Y := Y)).ratio 1 (show 0 < 10^9 by decide)
  simp only [Int.cast_one,one_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁
  unfold lowJet lowTarget
  refine (hm.add (Holds.sum _ fun i hi => Holds.sum _ fun j hj => ?_)).sub h₁
  exact ((contracted_holds hr ht hT hz hM (hi.trans_le (by cases s <;> decide : 3 ≤ nr s))
    (hj.trans_le (by cases s <;> decide : 2 ≤ nt s))).mul (cheb_holds (radial_holds s hr) i)).mul
    (cheb_holds (temporal_holds s ht) j)

private theorem total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [total,sum_range_zero]
  | succ n ih => rw [total,sum_range_succ,ih]

theorem highBudget_eq (s : Strip) (b : ℕ → ℕ → Jet) :
    highBudget s b = tailSum s (fun i j => (b i j).bound) := by
  simp only [highBudget,total_eq,tailSum]

private theorem compare_real (a : ℕ) (b : ℤ) (h : decide ((a : ℤ) ≤ b) = true) :
    (a : ℝ)/unit ≤ (b : ℝ)/unit := by
  apply div_le_div_of_nonneg_right _ unit_pos.le
  exact_mod_cast (of_decide_eq_true h : (a : ℤ) ≤ b)

set_option exponentiation.threshold 512 in
theorem test_of_check (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (ht : Holds X Y t τ) (hz : Holds X Y z χ)
    (hc : ∀ w u v ν, Cell s τ χ w u v ν → Holds X Y r (√(scaleSq τ χ ν)) ∧
      Holds X Y T (center τ χ ν) ∧ ∀ m ≤ 29, ∀ j ≤ m, Holds X Y (M m j) (approxM τ u v χ m j))
    (h : check s r t T z M = true) : Test s τ χ := by
  apply test_of_bounds
  intro w u v ν hw
  obtain ⟨hr,hT,hM⟩ := hc w u v ν hw
  let b := contractedJet s r t T z M
  refine ⟨fun i j => ((b i j).bound:ℝ)/unit,lowTarget s τ χ u v ν,0,
    fun i hi j hj _ => (contracted_holds hr ht hT hz hM hi hj).abs_le hX hY,by simp,?_⟩
  rw [add_zero,tailSum_natCast_div,← highBudget_eq]
  refine le_trans ?_ ((low_holds s hr ht hT hz hM).lower_le hX hY)
  exact compare_real (highBudget s b) (lowJet s r t (M 0 0) b).lower h

end
end SphericalCovering.AngularLoss.Exterior.FieldCost.Jet
