module

public import GaussRationalList

@[expose] public section

namespace ThresholdCounting.Normal.RationalRun
open Counted ProductPanel Finset

/-- Growth is measured on the *original* encoding. Clearing can shrink it as well as
expand it, so the growth hypothesis cannot just be applied to the new input length. -/
def Growth (k L c' : ℕ) : Prop := k * Nat.log 2 (Nat.log 2 L) ≤ c' * Nat.log 2 L

abbrev beta (c c' d : ℕ) := growG ((4 * d + 48) * d + c) c'

abbrev exponent (β d : ℕ) := (3 * d + 37) * (6 * gaussE2 β d + 122)

variable {I K : Type} {J : K → Type} {d L : ℕ} {ε : ℚ}

/-- Includes the threshold as well as all constant monomials. -/
def Small [∀ k, Fintype (J k)] (f : ∀ k, J k → Monomial I) (a : K → ℚ) (L c : ℕ) : Prop :=
  ∀ k, (a k).num.natAbs + ∑ j, (f k j).coeff.num.natAbs ≤ L ^ c

variable [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]
  (he : 0 < ε) (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)

abbrev gridWidths := widths ((theGrid (Fintype.card I) (Fintype.card K) d he).localTables
  (scaledF (factor I K d ε) f) (scaledF_degree _ hd)) (scaledA (factor I K d ε) a)

omit [DecidableEq K] in
lemma width_le (hL : 2 ≤ L) (hv : Fintype.card I ≤ L) (hk : Fintype.card K ≤ L)
    (hint : ∀ k j, (f k j).coeff.den = 1) (hai : ∀ k, (a k).den = 1)
    {c : ℕ} (hS : Small f a L c) (i : K) :
    gridWidths he f hd a i + 2 ≤ ((4 * d + 48) * d + c + 2) * (Nat.log 2 (L + ⌈1/ε⌉₊) + 1) := by
  have hE : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨ha,hm⟩ := grid_param_bounds (d := d) he hv hk le_rfl (by omega)
  let A := radius (Grid.tolerance (Fintype.card I) (Fintype.card K) d ε)
  let Y := L + ⌈1/ε⌉₊
  have ham : A * cells A ≤ Y ^ (4 * d + 48) := by
    calc A * cells A ≤ Y ^ (d + 11) * Y ^ (3 * d + 37) := Nat.mul_le_mul ha hm
      _ = Y ^ (4 * d + 48) := by rw [← pow_add]; congr 1; omega
  have hs := grow_scoreBound (d := d) (radius_pos (tolerance_pos (Fintype.card I)
    (Fintype.card K) d he)) f (scaledF_degree _ hd) a hint hai i
  have hU : (A * cells A) ^ d * ((a i).num.natAbs + ∑ j, (f i j).coeff.num.natAbs) ≤
      Y ^ ((4 * d + 48) * d + c) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ham d)
      ((hS i).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) c))
  refine (Nat.add_le_add_right (log_le_of_le_pow (hs.trans hU)) 2).trans ?_
  rw [Nat.add_mul ((4 * d + 48) * d + c) 2]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)) _

omit [DecidableEq K] in
lemma widths_le (hL : 2 ≤ L) (hv : Fintype.card I ≤ L) (hk : Fintype.card K ≤ L)
    (hint : ∀ k j, (f k j).coeff.den = 1) (hai : ∀ k, (a k).den = 1)
    {c c' : ℕ} (hS : Small f a L c) (hg : Growth (Fintype.card K) L c') :
    PanelCost.size (gridWidths he f hd a) ≤ (L + ⌈1/ε⌉₊) ^ beta c c' d := by
  refine le_trans ?_ (growth _ _ _ ((4 * d + 48) * d + c) c' hL
    (Nat.ceil_pos.mpr (by positivity)) hk hg)
  unfold PanelCost.size
  rw [← card_univ (α := K), ← prod_const]
  exact prod_le_prod fun i _ => width_le he f hd a hL hv hk hint hai hS i

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)] in
private lemma charge {X b u v w z : ℕ} (hx : 2 ≤ X) (hu : u ≤ X ^ 20)
    (hv : v ≤ X ^ 64) (hw : w ≤ (X ^ 6) ^ 20) (hz : z ≤ (X ^ 6) ^ b) :
    u + (v + (w + z)) ≤ X ^ (6 * b + 122) := by
  rw [← pow_mul] at hw hz
  let n := 6 * b + 120
  have hm (j : ℕ) (hj : j ≤ n) : X ^ j ≤ X ^ n := Nat.pow_le_pow_right (by omega) hj
  have h4 : 4 * X ^ n ≤ X ^ (6 * b + 122) := by
    rw [mul_comm, show 6 * b + 122 = n + 2 by omega, pow_add X n 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2)
  have := hu.trans (hm _ (by omega))
  have := hv.trans (hm _ (by omega))
  have := hw.trans (hm _ (by omega))
  have := hz.trans (hm _ (by omega))
  omega

variable [∀ k, DecidableEq (J k)]
  (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))

private lemma scaled_solver {β X : ℕ} (le : L + ⌈1/ε⌉₊ ≤ X)
    (size : gaussInputSize io ko js (scaledF (factor I K d ε) f)
      (scaledA (factor I K d ε) a) ε + ⌈1/ε⌉₊ ≤ X^6)
    (hb : β = 2 * Fintype.card K ∨
      PanelCost.size (gridWidths he f hd a) ≤ (L + ⌈1/ε⌉₊) ^ β)
    (event : (K → Bool) → Bool) :
    (evaluate (collect io ko js he (scaledF (factor I K d ε) f)
      (scaledF_degree _ hd) (scaledA (factor I K d ε) a)) event).cost ≤ (X^6)^gaussE2 β d := by
  rw [collect_eq]
  rcases hb with rfl | panel
  · exact (gauss_bit_cost io ko js he _ (scaledF_degree (factor I K d ε) hd) _ event).2.trans
      (Nat.pow_le_pow_left size _)
  · exact gauss_bit_cost_gen io ko js he _ (scaledF_degree (factor I K d ε) hd) _ event _ _ size
      (panel.trans (Nat.pow_le_pow_left (le.trans (Nat.le_self_pow (by decide : 6 ≠ 0) X)) _))
/-- Charge the original clearing, construction of the grid scale, rescaling of the
stored integer data and the entire estimate. The integer length only has an upper
bound. In particular it need not dominate the rational length. -/
lemma integer_cost (hL : 2 ≤ L) (hv : Fintype.card I ≤ L) (hk : Fintype.card K ≤ L)
    (hsize : gaussInputSize io ko js f a ε ≤ L ^ 10) {cost β : ℕ} (hc : cost ≤ L ^ 20)
    (hb : β = 2 * Fintype.card K ∨
      PanelCost.size (gridWidths he f hd a) ≤ (L + ⌈1/ε⌉₊) ^ β)
    (event : (K → Bool) → Bool) :
    (evaluate (do tick cost; integer io ko js he f hd a) event).cost ≤
      (L + ⌈1/ε⌉₊) ^ exponent β d := by
  let Y := L + ⌈1/ε⌉₊
  let X := Y ^ (3 * d + 37)
  let A := radius (Grid.tolerance (Fintype.card I) (Fintype.card K) d ε)
  let σ := factor I K d ε
  have hE : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hY : 2 ≤ Y := by omega
  have hX (j : ℕ) (hj : j ≤ 3 * d + 37) : Y ^ j ≤ X := Nat.pow_le_pow_right (by omega) hj
  have hyx : Y ≤ X := (pow_one Y).symm.le.trans (hX 1 (by omega))
  have hx : 2 ≤ X := hY.trans hyx
  have hlx := hsize.trans ((Nat.pow_le_pow_left (show L ≤ Y from Nat.le_add_right ..) 10).trans
    (hX _ (by omega)))
  obtain ⟨ha,hm⟩ := grid_param_bounds (d := d) he hv hk le_rfl (by omega)
  have hdX : d ≤ X := (Nat.le_succ d).trans ((succ_le_pow_self hY d).trans (hX d (by omega)))
  obtain ⟨r1,r2⟩ := grow_poly X _ A (mS A) d (scalarBits ε) (Fintype.card I) (Fintype.card K)
    ⌈1/ε⌉₊ hx hlx (ha.trans (hX _ (by omega))) hm hdX ((gis_eps io ko js f a ε).trans hlx)
    (by omega) (by omega) (by omega)
  have hs : Fits σ (mS A * d) := by
    change Fits ((mS A ^ d : ℕ) : ℚ) _
    rw [Nat.cast_pow]
    exact (Fits.nat (le_two_pow_self _)).pow d
  have hu := hc.trans (Nat.pow_le_pow_left (show L ≤ X by omega) 20)
  have hh := (cgrowScale_cost (Fintype.card I) (Fintype.card K) d ε).trans r1
  have hw := (cscale_cost io ko js f a ε hs).trans
    (Nat.pow_le_pow_left ((Nat.le_add_right _ ⌈1/ε⌉₊).trans r2) 20)
  have hs' := (Nat.add_le_add_right (gis_scaled io ko js f a ε hs) ⌈1/ε⌉₊).trans r2
  have hz := scaled_solver he f hd a io ko js hyx hs' hb event
  rw [integer_eq, exponent, pow_mul]
  have h := charge hx hu hh hw hz
  simp only [evaluate, bind_cost, bind_val, tick_cost, Nat.add_assoc] at h ⊢
  exact h

#print axioms width_le
#print axioms widths_le
#print axioms integer_cost

end ThresholdCounting.Normal.RationalRun
