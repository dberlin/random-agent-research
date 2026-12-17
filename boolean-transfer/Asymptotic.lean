module
public import Transfer
public import Cyclotomic

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset Module
open scoped Classical
variable {m D p n k N T : ℕ}

def extendBits (m D : ℕ) : Cube m →ₗ[Bit] Cube D where
  toFun x i := if h : i.val < m then x ⟨i.val,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i.val < m <;> simp [h]
  map_smul' a x := by funext i; by_cases h : i.val < m <;> simp [h]

/-- Polynomial-basis coordinates in the explicit trinomial field. -/
def encoding {j : ℕ} (hd : m ≤ 2*3^j) : Encoding m (2*3^j) (Extension j) := by
  let b := (powerCoords j).equivFun
  refine ⟨b,b.symm.toLinearMap.comp (extendBits m (2*3^j)),fun x y h => ?_⟩
  have he : extendBits m (2*3^j) x = extendBits m (2*3^j) y := b.symm.injective h
  funext i; simpa [extendBits,i.isLt] using congrFun he (Fin.castLE hd i)

def width (m : ℕ) := 2*3^(Nat.clog 3 ((11*m+1)/2))

theorem width_bounds (hm : 1 ≤ m) : 11*m ≤ width m ∧ width m < 33*m := by
  have hlo := Nat.le_pow_clog (by decide : 1 < 3) ((11*m+1)/2)
  have hx : 1 < (11*m+1)/2 := by omega
  have hhi := Nat.pow_pred_clog_lt_self (by decide : 1 < 3) hx
  have hu := Nat.clog_pos (by decide : 1 < 3) hx
  unfold width; constructor
  · omega
  · rw [← Nat.succ_pred_eq_of_pos hu, pow_succ]; omega

def padding (n : ℕ) := n - (n/70 + (width (n/70) + width (n/70)))

theorem layout (hn : 70 ≤ n) :
    1 ≤ n/70 ∧ n ≤ 140*(n/70) ∧ 0 < padding n ∧ n/70 + (width (n/70) + width (n/70)) + padding n = n := by
  have h := width_bounds (show 1 ≤ n/70 by omega)
  unfold padding; omega

def rate (k : ℕ) := 280 * budget (140*k)

theorem budget_pos (k : ℕ) : 0 < budget k := by unfold budget; dsimp; positivity

theorem rate_pos (k : ℕ) : 0 < rate k := Nat.mul_pos (by decide) (budget_pos _)

/-- Double exponential in O(k log²(2k)), including the loss from field
inputs and the density averaging. -/
theorem rate_bound (hk : 1 ≤ k) :
    rate k ≤ 2^(2^((2:ℕ)^50*k*(Nat.clog 2 (2*k))^2)) := by
  let d := 2^14 * (140*k+1)
  let l := Nat.clog 2 (2*k)
  have hl : 1 ≤ l := Nat.clog_pos (by decide) (by omega)
  have hd : d ≤ 2^22*k := by unfold d; omega
  have hcl : Nat.clog 2 d ≤ 22+l := by
    rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
    exact hd.trans (Nat.mul_le_mul_left _ ((show k ≤ 2*k by omega).trans (Nat.le_pow_clog (by decide) _)))
  have hs : 8*Nat.clog 2 d + 1 ≤ 185*l := by omega
  let t := 15 * (128*d*(8*Nat.clog 2 d+1)^2)
  have ht : t + 4 ≤ 2^50*k*l^2 := by
    have h := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (Nat.mul_le_mul_left 128 hd) (Nat.pow_le_pow_left hs 2))
    have hl' : 1 ≤ k*l^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold t; nlinarith only [h, hl']
  change 280 * 2^(2^t) ≤ _
  have h1 : 9 + 2^t ≤ 2^(2^50*k*l^2) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) ht)
    rw [pow_add]; have h2 := Nat.one_le_pow t 2 (by decide); omega
  exact (Nat.mul_le_mul_right _ (show 280 ≤ 2^9 by decide)).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h1)

def largeFamily (hn : 70 ≤ n) : Input (n/70) (width (n/70)) (padding n) → Bit :=
  let h := (width_bounds (layout hn).1).1
  family (encoding (j := Nat.clog 3 ((11*(n/70)+1)/2)) (show n/70 ≤ width (n/70) by omega))

/-- Quantitative lower bound for one family, uniformly in the time budget.
The multiplicative statement is exactly the logarithmic bound with the
right side rounded down. The threshold for extraction does not depend on k. -/
theorem asymptotic {M : ℕ} (extract : ∀ m ≥ M, ∀ k ≥ 1, Extraction m k)
    (hn : 70 ≤ n) (hM : 70*M ≤ n) :
    Quintic (largeFamily hn) ∧ (
    ∀ c : Bit, (univ.filter fun x => largeFamily hn x = c).card * 2 = 2^n) ∧
    ∀ k ≥ 1, ∀ {N T : ℕ} (P : Program (Wires (n/70) (width (n/70)) (padding n)) N), T ≤ k*n →
      ∀ c : Bit, (∀ x, P.accepts T (wireEquiv _ _ _ x) → largeFamily hn x = c) →
      (P.accepted T).card * 2^(n/rate k) ≤ N * 2^n := by
  obtain ⟨hm,hnm,hp,he⟩ := layout hn
  have hd := (width_bounds hm).1
  let e := encoding (j := Nat.clog 3 ((11*(n/70)+1)/2)) (show n/70 ≤ width (n/70) by omega)
  have hc : Fintype.card (Input (n/70) (width (n/70)) (padding n)) = 2^n := by rw [input_size, he]
  refine ⟨family_degree e, fun c => (balanced e hp c).trans hc, ?_⟩
  intro k hk N T P ht c hs
  have ht' : T ≤ 140*k*(n/70) := ht.trans (by rw [mul_comm 140 k, mul_assoc]; exact Nat.mul_le_mul_left _ hnm)
  by_cases ha : 0 < n/rate k
  · have hq : n/rate k + 1 ≤ n/70/budget (140*k) := by
      have hb := budget_pos (140*k)
      have hmul := Nat.div_mul_le_self n (rate k)
      have haux : 2 * (n/rate k) * budget (140*k) ≤ n/70 := by
        have heq : 140*(2*(n/rate k)*budget (140*k)) = n/rate k * rate k := by
          unfold rate; ring
        omega
      apply (Nat.le_div_iff_mul_le hb).mpr
      exact (Nat.mul_le_mul_right _ (show n/rate k + 1 ≤ 2*(n/rate k) by omega)).trans haux
    rw [← hc]
    exact transfer e hm hd hp (extract _ (by omega) _ (by omega)) P ht' c hs _ hq
  · rw [Nat.eq_zero_of_not_pos ha, pow_zero, mul_one]
    have hc' := Fintype.card_congr (wireEquiv (n/70) (width (n/70)) (padding n))
    refine (card_le_univ _).trans ?_
    rw [← hc', hc]; exact Nat.le_mul_of_pos_left _ P.source.pos

#print axioms encoding
#print axioms rate_bound
#print axioms asymptotic
end BooleanTransfer
