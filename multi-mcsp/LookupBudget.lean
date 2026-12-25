module

public import BinaryTable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical

/-- The last group can be short, both for blocks and for batches. -/
def groups (n d : ℕ) := (n + d - 1) / d

private theorem rounding (n : ℕ) {d : ℕ} (hd : 0 < d) :
    n ≤ groups n d * d ∧ groups n d * d ≤ n + d := by
  have lower := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n + d - 1) / d))
  rw [Nat.succ_mul] at lower
  have upper := Nat.div_mul_le_self (n + d - 1) d
  unfold groups
  omega

/-- Literal charge of `lookup`, including the decoder for every padded slot. -/
def gateBudget (m r h b ℓ : ℕ) : ℕ :=
  let t := groups m (2^b)
  let q := groups (2^b) ℓ
  2 + t * (2 + h * 2) + q * ℓ * (2 + b * 2) + q * (2^ℓ - 1) + r * t * (q + 2)

theorem fits_gateBudget {D : Type} {m r h b ℓ : ℕ}
    (hi : Fin h → D) (lo : Fin b → D) (block : Fin (groups m (2^b)) → Finset (Fin h))
    (slot : Fin (groups (2^b) ℓ) → Fin ℓ → Finset (Fin b))
    (addr : Fin m → Fin (groups m (2^b)) × Fin (groups (2^b) ℓ) × Fin ℓ)
    (bits : Fin m → Finset (Fin r)) :
    Fits (univ.image (readTable hi lo block slot addr bits)) (gateBudget m r h b ℓ) := by
  simpa only [Fintype.card_fin, gateBudget] using lookup hi lo block slot addr bits

/-- A decoder that skips the padding pays no more. -/
theorem unpadded_le (m r h b : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    let t := (m + 2^b - 1) / 2^b
    let q := (2^b + ℓ - 1) / ℓ
    2 + t * (2 + h * 2) + 2^b * (2 + b * 2) + q * (2^ℓ - 1) + r * t * (q + 2) ≤
      gateBudget m r h b ℓ := by
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (rounding (2^b) hℓ).1) _) _) _

/-- Use only the actual address length on tiny tables. Otherwise the block
    capacity is the cube of the next power of two at least `k`. -/
def lowWidth (k m : ℕ) := min (Nat.clog 2 m) (3 * Nat.clog 2 k)

def highWidth (k m : ℕ) := Nat.clog 2 m - lowWidth k m

def batchWidth (k : ℕ) := k - 6 * Nat.clog 2 k

def dyadicBudget (k m r : ℕ) := gateBudget m r (highWidth k m) (lowWidth k m) (batchWidth k)

theorem address_rounding (k m : ℕ) :
    highWidth k m + lowWidth k m = Nat.clog 2 m ∧
    groups m (2 ^ lowWidth k m) ≤ 2 ^ highWidth k m := by
  have split : highWidth k m + lowWidth k m = Nat.clog 2 m :=
    Nat.sub_add_cancel (min_le_left _ _)
  refine ⟨split, ?_⟩
  have h := Nat.le_pow_clog (b := 2) (by decide) m
  rw [← split, Nat.pow_add] at h
  unfold groups
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.succ_mul]
  have : 0 < 2 ^ lowWidth k m := by positivity
  omega

/-- Multiply by the batch width before estimating. This keeps the leading
    `m*r` term exact: the two ceilings cost at most one block and one batch. -/
private theorem weighted {m r h b ℓ t q B k C X : ℕ}
    (hh : h ≤ 2*k) (hb : b ≤ 2*k) (hr : r ≤ 2*k) (hk : 1 ≤ k) (he : ℓ ≤ k)
    (ht : t*B ≤ m+B) (hq : q*ℓ ≤ B+ℓ)
    (htk : t*k^2 ≤ (C+1)*X) (hBk : B*k^2 ≤ X) (hkk : k*k^2 ≤ X)
    (hmask : (B+ℓ)*2^ℓ ≤ 2*X) :
    ℓ * (2 + t * (2 + h * 2) + q * ℓ * (2 + b * 2) + q * (2^ℓ - 1) + r*t*(q+2)) ≤
      m*r + (12*C+30)*X := by
  have hX : k ≤ X := (Nat.le_mul_of_pos_right k (by positivity : 0 < k^2)).trans hkk
  have hz : ℓ*2 ≤ 2*X := by omega
  have hd : ℓ*(t*(2+h*2)) ≤ 6*((C+1)*X) := by
    calc
      _ ≤ k*(t*(6*k)) := Nat.mul_le_mul he (Nat.mul_le_mul_left _ (by omega))
      _ = 6*(t*k^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ htk
  have hl : ℓ*(q*ℓ*(2+b*2)) ≤ 12*X := by
    calc
      _ ≤ k*((B+k)*(6*k)) := Nat.mul_le_mul he
        (Nat.mul_le_mul (hq.trans (Nat.add_le_add_left he B)) (by omega))
      _ = 6*(B*k^2 + k*k^2) := by ring
      _ ≤ 6*(X+X) := Nat.mul_le_mul_left _ (Nat.add_le_add hBk hkk)
      _ = _ := by ring
  have hm : ℓ*(q*(2^ℓ-1)) ≤ 2*X := by
    rw [← Nat.mul_assoc, Nat.mul_comm ℓ q]
    exact (Nat.mul_le_mul hq (Nat.sub_le _ _)).trans hmask
  have ha : ℓ*(r*t*(q+2)) ≤ m*r + 2*X + 6*((C+1)*X) := by
    calc
      _ = r*t*(q*ℓ+2*ℓ) := by ring
      _ ≤ r*t*(B+ℓ+2*ℓ) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hq _)
      _ = (t*B)*r + 3*r*t*ℓ := by ring
      _ ≤ (m+B)*r + 3*(2*k)*t*k := Nat.add_le_add (Nat.mul_le_mul_right _ ht)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)) he)
      _ = m*r + B*r + 6*(t*k^2) := by ring
      _ ≤ _ := by
        have hkr : k ≤ k^2 := by simpa [sq] using Nat.le_mul_of_pos_right k hk
        have hx : B*r ≤ 2*X := calc
          _ ≤ B*(2*k^2) := Nat.mul_le_mul_left _ (by omega)
          _ = 2*(B*k^2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hBk
        exact Nat.add_le_add (Nat.add_le_add_left hx _) (Nat.mul_le_mul_left _ htk)
  simp only [Nat.mul_add] at *
  linarith only [hz, hd, hl, hm, ha]

private theorem weighted_dyadic {C k m r : ℕ} (hk : 1 ≤ k) (hc : C ≤ k)
    (hj : 12 * Nat.clog 2 k ≤ k) (hm : m ≤ C * 2^k) (hr : r ≤ k+C) :
    batchWidth k * dyadicBudget k m r ≤ m*r + (12*C+30)*2^k := by
  let j := Nat.clog 2 k
  let b := lowWidth k m
  let B := 2^b
  let t := groups m B
  let e := batchWidth k
  have he : 0 < e := by unfold e batchWidth; omega
  have hek : e ≤ k := Nat.sub_le _ _
  have hex : 6*j+e = k := by unfold e batchWidth j; omega
  have haddr : Nat.clog 2 m ≤ k+C := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add, Nat.mul_comm]
    exact hm.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hb : b ≤ 3*j := min_le_right _ _
  have hjk : 12*j ≤ k := hj
  have ht := (rounding m (by positivity : 0 < B)).2
  have hpow := Nat.le_pow_clog (b := 2) (by decide) k
  have hB : B ≤ 2^(3*j) := Nat.pow_le_pow_right (by decide) hb
  have hk3 : k ≤ 2^(3*j) := hpow.trans (Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  have hcub {y : ℕ} (hy : y ≤ 2^(3*j)) : y*k^2 ≤ 2^k := by
    calc
      _ ≤ 2^(3*j)*(2^j)^2 := Nat.mul_le_mul hy (Nat.pow_le_pow_left hpow _)
      _ = 2^(3*j+j*2) := by rw [Nat.pow_add, Nat.pow_mul 2 j]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hblocks : t*k^2 ≤ (C+1)*2^k := by
    rw [Nat.succ_mul]
    by_cases small : Nat.clog 2 m ≤ 3*j
    · have hmB : m ≤ B := by
        unfold B b lowWidth
        rw [min_eq_left small]
        exact Nat.le_pow_clog (by decide) _
      have ht1 : t ≤ 1 := by
        apply Nat.le_of_lt_succ
        unfold t groups
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have : 0 < B := by positivity
        omega
      have h2 : k^2 ≤ 2^k := (Nat.le_mul_of_pos_left _ hk).trans (hcub hk3)
      exact (Nat.mul_le_mul_right _ ht1).trans (by rw [Nat.one_mul]; omega)
    · have hkB : k^2 ≤ B := by
        unfold B b lowWidth
        rw [min_eq_right (le_of_not_ge small)]
        apply (Nat.pow_le_pow_left hpow 2).trans
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hBX : B ≤ 2^k := (Nat.le_mul_of_pos_right _ (by positivity : 0 < k^2)).trans (hcub hB)
      exact (Nat.mul_le_mul_left _ hkB).trans (ht.trans (Nat.add_le_add hm hBX))
  have hmask : (B+e)*2^e ≤ 2*2^k := calc
    _ ≤ (2^(6*j)+2^(6*j))*2^e := Nat.mul_le_mul_right _ (Nat.add_le_add
      (hB.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      ((hek.trans hk3).trans (Nat.pow_le_pow_right (by decide) (by omega))))
    _ = 2*2^k := by rw [← two_mul, Nat.mul_assoc, ← Nat.pow_add, hex]
  exact weighted (h := highWidth k m) (b := b) (r := r) (by unfold highWidth; omega)
    (by omega) (by omega) hk hek ht (rounding B he).2 hblocks (hcub hB) (hcub hk3) hmask

/-- A finite version of the lookup estimate. It retains the dependence on the
    word length, in particular for the short words in a monotone list. -/
theorem dyadic_rate {C k m r : ℕ} (hk : 1 < k) (hc : C ≤ k)
    (hj : 12 * Nat.clog 2 k ≤ k) (hm : m ≤ C * 2^k) (hr : r ≤ k+C) :
    k * dyadicBudget k m r ≤ m*r + ((48*C+60)*Nat.clog 2 k)*2^k := by
  let j := Nat.clog 2 k
  let e := batchWidth k
  have hj1 : 1 ≤ j := Nat.clog_pos (by decide) hk
  have he : 0 < e := by unfold e batchWidth; omega
  have hke : k ≤ 2*e := by unfold e batchWidth; omega
  have split : k = e+6*j := by unfold e batchWidth j; omega
  have hrr : r ≤ 4*e := by omega
  apply Nat.le_of_mul_le_mul_left _ he
  calc
    _ = k * (e * dyadicBudget k m r) := by ring
    _ ≤ k * (m*r + (12*C+30)*2^k) := Nat.mul_le_mul_left _
      (weighted_dyadic (by omega) hc hj hm hr)
    _ = (e+6*j)*(m*r) + k*((12*C+30)*2^k) := by rw [Nat.mul_add, ← split]
    _ = e*(m*r) + 6*j*(m*r) + k*((12*C+30)*2^k) := by ring
    _ ≤ e*(m*r) + 6*j*((C*2^k)*(4*e)) + (2*e*j)*((12*C+30)*2^k) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hrr)) _)
        (Nat.mul_le_mul_right _ (hke.trans (Nat.le_mul_of_pos_right _ hj1)))
    _ = _ := by ring

theorem clog_small (z : ℕ) {k : ℕ} (hk : 2^(2*z+4) < k) : z * Nat.clog 2 k ≤ k := by
  have h1 : 1 < k := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hk
  have hj : 2*z+4 < Nat.clog 2 k := by
    by_contra! h
    exact hk.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h)
  have sq_le (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.pow_succ 2]
      nlinarith
  have h2 : 2 ^ Nat.clog 2 k ≤ k*2 := by
    have h := Nat.pow_pred_clog_lt_self 2 h1
    have eq : (Nat.clog 2 k).pred.succ = Nat.clog 2 k := by rw [Nat.pred_eq_sub_one]; omega
    have hp := Nat.mul_le_mul_right 2 h.le
    rwa [← Nat.pow_succ, eq] at hp
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  calc
    _ = (2*z)*Nat.clog 2 k := by ring
    _ ≤ (Nat.clog 2 k)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := (sq_le _ (by omega)).trans h2

/-- Uniform in the table and the word length. No lower bound on `m` is needed.
    The shared cutoff ensures nonempty batches as well as the gate bound. -/
theorem dyadic_eventually (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, 0 < batchWidth k ∧ ∀ m r : ℕ, m ≤ C*2^k → r ≤ k+C →
      (dyadicBudget k m r : ℝ) ≤ m + ε * 2^k := by
  obtain ⟨z,hz⟩ := exists_nat_gt ((((C : ℝ)*C+48*C+60))/ε)
  refine ⟨C + 2^(2*(z+12)+4) + 2, ?_⟩
  intro k hk
  have h1 : 1 < k := (Nat.le_add_left 2 _).trans hk
  have hc : C ≤ k := (Nat.le_add_right C _).trans ((Nat.le_add_right _ 2).trans hk)
  have hj := clog_small (z+12) (k := k) (by omega)
  rw [Nat.add_mul] at hj
  refine ⟨by unfold batchWidth; omega, ?_⟩
  intro m r hm hr
  have hj1 : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) h1
  have bound : k * dyadicBudget k m r ≤ k*m + ((C*C+48*C+60)*Nat.clog 2 k)*2^k := calc
    _ ≤ m*r + ((48*C+60)*Nat.clog 2 k)*2^k := dyadic_rate h1 hc (by omega) hm hr
    _ ≤ m*k + (C*2^k)*C + ((48*C+60)*Nat.clog 2 k)*2^k := by
      apply Nat.add_le_add_right
      refine (Nat.mul_le_mul_left _ hr).trans ?_
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
    _ ≤ m*k + (C*2^k)*C*Nat.clog 2 k + ((48*C+60)*Nat.clog 2 k)*2^k :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hj1) _) _
    _ = _ := by ring
  have hcoef : ((C : ℝ)*C+48*C+60)*Nat.clog 2 k ≤ k*ε := by
    calc
      _ ≤ (z*ε)*(Nat.clog 2 k : ℝ) := mul_le_mul_of_nonneg_right
        ((div_lt_iff₀ hε).mp hz).le (by positivity)
      _ = ((z * Nat.clog 2 k : ℕ) : ℝ)*ε := by rw [Nat.cast_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hε.le
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k)
  have hb := (Nat.cast_le (α := ℝ)).mpr bound
  push_cast at hb
  refine hb.trans ?_
  rw [mul_add (k : ℝ), ← mul_assoc (k : ℝ) ε]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (by positivity))

/-- The same uniform estimate for actual binary tables on the shortest address,
    including zero on every unused address (`binaryTable_unused`). -/
theorem binaryLookup_eventually (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {m : ℕ} {D : Type} {R : Type*} [Fintype R],
      m ≤ C*2^k → Fintype.card R ≤ k+C →
      ∀ (pos : Fin (Nat.clog 2 m) → D) (word : Fin m → R → Bool),
        Fits (univ.image (binaryTable pos word)) (dyadicBudget k m (Fintype.card R)) ∧
        (dyadicBudget k m (Fintype.card R) : ℝ) ≤ m + ε * 2^k := by
  obtain ⟨K,hK⟩ := dyadic_eventually C hε
  refine ⟨K, ?_⟩
  intro k hk m D R inst hm hr
  obtain ⟨he,cost⟩ := hK k hk
  rw [← (address_rounding k m).1]
  intro pos word
  obtain ⟨p,hp,np,avail⟩ := binaryLookup pos word he
  exact ⟨⟨p,hp,np.trans (unpadded_le _ _ _ _ he),avail⟩, cost _ _ hm hr⟩

#check fits_gateBudget
#check dyadic_rate
#check dyadic_eventually
#print axioms fits_gateBudget
#print axioms unpadded_le
#print axioms address_rounding
#print axioms dyadic_rate
#print axioms dyadic_eventually
#check binaryLookup_eventually
#print axioms binaryLookup_eventually
end Multi.Lookup
end
