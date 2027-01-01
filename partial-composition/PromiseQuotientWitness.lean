module

public import PromiseQuotientLocal
public import PromiseQuotientAccounting
public import PromiseQuotientPanel

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction PriceDensity Spectral ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D j q : ℕ} {K : Finset (Finset I)}
    {φ : Cube I → ℝ} {f : Promise (Cube I)} {w : I → ℕ}

/-- The dyadic ranges partition the labels. A character is specified by
its restrictions to them, so an active component requires the existence
of a single completing tuple with nonzero signed moment. The displayed
strict inequality is exactly `k ≤ ceil(factor*D/2^i)`. -/
def active (K : Finset (Finset I)) (D : ℕ) (w : I → ℕ) (φ : Cube I → ℝ)
    (j : ℕ) (A : Finset (Band D (tag w) j)) :=
  ∃ T : Patterns D (tag w), T j = A ∧ (∑ z, φ z*wave (range (topBin D)) T z) ≠ 0 ∧
    ∀ i ∈ range (topBin D), ∃ k, MinLength (localGroup K D (tag w) i) (T i) k ∧
      2^i*k < factor*D+2^i

def panel (K : Finset (Finset I)) (D : ℕ) (w : I → ℕ) (φ : Cube I → ℝ) (j : ℕ) :=
  panelPrice (localGroup K D (tag w) j) (active K D w φ j)

def mass (K : Finset (Finset I)) (D : ℕ) (w : I → ℕ) (φ : Cube I → ℝ) :=
  ∑ j ∈ range (topBin D), 2^j * panel K D w φ j

lemma select_lengths (both : ∀ i, Unbounded.Nonconstant (g i)) (cap : ∀ i, actual g i ≤ D)
    (dp : 0 < D) (hq : 0 < q) (c : Closed K) (test : Witness f φ)
    {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (1/3)) :
    ∃ l u : ℕ → ℕ, (∑ j ∈ range (topBin D), u j) ≤ 3^6*D ∧
      quotientCost K (actual g) φ ≤ (∑ j ∈ range (topBin D), 2*2^j*l j) ∧
      ∀ j ∈ range (topBin D), l j ≤ panel K D (actual g) φ j ∧
        q^2*(2^j*l j) ≤ spend q*u j + q^2*(2^j*threshold D q j) + 2^j*panel K D (actual g) φ j := by
  let S := range (topBin D)
  let w := actual g
  let live := active K D w φ
  let b := panel K D w φ
  let rule := priceRule D q w K live b
  have cover (i) : bucket D (tag w i) ∈ S := by
    rw [bucket_tag cap]
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (cap i)))
  have sub : S ⊆ range (topBin D+1) := range_mono (Nat.le_succ _)
  have H (j) : Panel (localGroup K D (tag w) j) (live j) (b j) :=
    fullPanel (local_closed c D (tag w) j) (live j)
  obtain ⟨T,u,valid,total,hit⟩ := select_path (law:=rule) test (amplified a) cover sub
    (fun j hj => stage_transfer (active:=live) (B:=b) both cap dp hj hq c (H j))
  have point (j : ℕ) : ∃ k, j ∈ S → MinLength (localGroup K D (tag w) j) (T j) k ∧ k ≤ limit D j ∧
      (live j (T j) → q^2*(2^j*k) ≤ spend q*u j + q^2*(2^j*threshold D q j) + 2^j*b j) := by
    by_cases hj : j ∈ S
    · obtain ⟨k,h⟩ := valid j hj
      exact ⟨k,fun _ => h⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose l law using point
  have eligible (j : ℕ) : live j (T j) := by
    refine ⟨T,rfl,hit,fun i hi => ⟨l i,(law i hi).1,?_⟩⟩
    have h := (Nat.mul_le_mul_left (2^i) (law i hi).2.1).trans (limit_bound D i)
    exact h.trans_lt (Nat.lt_add_of_pos_right (by positivity))
  refine ⟨l,u,total,?_,fun j hj => ⟨(H j).occupied (eligible j) (law j hj).1,
    (law j hj).2.2 (eligible j)⟩⟩
  exact merged_cost c S (fun j => 2*2^j) T l
    (fun _ _ i => (band_price (fun i => Unbounded.bdeg_pos (both i)) cap i).2)
    (fun i hi => (law i hi).1) hit

/-- Arbitrary subgroups, arbitrary signed witnesses on reachable legal
labels, and all actual nonconstant blocks. No hypothesis of symmetry,
nonempty active layers, or independence of the signed law is used. -/
theorem quotient_bound (both : ∀ i, Unbounded.Nonconstant (g i)) (cap : ∀ i, actual g i ≤ D)
    (dp : 0 < D) (c : Closed K) (test : Witness f φ)
    {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (1/3)) :
    (quotientCost K (actual g) φ)^3 ≤ constant * D^2 * mass K D (actual g) φ := by
  apply PriceQuotient.optimize dp
  · obtain ⟨l,u,_,witness,h⟩ := select_lengths both cap dp (by decide : 0 < 1) c test a
    apply witness.trans
    rw [mass,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h j hj).1)
  intro q hq low
  obtain ⟨l,u,total,witness,h⟩ := select_lengths both cap dp hq c test a
  exact accounting (b:=panel K D (actual g) φ) dp hq (fun i hi => (h i hi).2) total witness low

/-- Unconditional in the choice of K; the one-time discount additionally
requires the specified agreement on support, not on the whole cube. -/
theorem quotient_discount (both : ∀ i, Unbounded.Nonconstant (g i)) (cap : ∀ i, actual g i ≤ D)
    (dp : 0 < D) (c : Closed K) (test : Witness f φ)
    {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (1/3))
    {W A : ℕ} (cheap : Discount K (actual g) φ A)
    (pure : ∀ S, moment φ S ≠ 0 → W ≤ ∑ i ∈ S, actual g i) :
    (W-A)^3 ≤ constant * D^2 * mass K D (actual g) φ := by
  have nonzero : ∃ S, moment φ S ≠ 0 := by
    by_contra! miss
    have h (z) : φ z = 0 := by
      rw [walsh_expansion φ z]
      apply sum_eq_zero
      intro S _
      rw [walshCoeff,unifAvg,show (∑ y, φ y * walsh S y) = 0 from miss S,smul_zero,zero_mul]
    have eq := test.mass
    simp [h] at eq
  have le := discount_once c cheap pure nonzero
  exact (Nat.pow_le_pow_left (by omega : W-A ≤ quotientCost K (actual g) φ) _).trans
    (quotient_bound both cap dp c test a)

end PartialComposition.PriceQuotient
