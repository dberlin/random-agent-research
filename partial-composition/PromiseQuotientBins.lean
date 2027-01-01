module

public import PromiseQuotientMerge
public import PromiseQuotientSweep

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction PriceDensity Spectral ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {w : I → ℕ} {D j q : ℕ} {K : Finset (Finset I)}

/-- Strip the absolute offset from the older extraction buckets. Under
the price cap these are exactly the paper's unmerged dyadic bins. -/
def tag (w : I → ℕ) (i : I) := 2^(34 + Nat.log 2 (w i))

omit [Fintype I] in
lemma bucket_tag (cap : ∀ i, w i ≤ D) (i : I) : bucket D (tag w i) = Nat.log 2 (w i) := by
  have h := Nat.log_mono_right (b:=2) (cap i)
  rw [bucket,tag,Nat.log_pow (by decide)]
  omega

omit [Fintype I] in
lemma band_price (pos : ∀ i, 0 < w i) (cap : ∀ i, w i ≤ D) (i : Band D (tag w) j) :
    2^j ≤ w i.val ∧ w i.val ≤ 2*2^j := by
  have eq := (bucket_tag cap i.val).symm.trans i.property
  have proof (a : ℕ) (ha : 0 < a) : 2^Nat.log 2 a ≤ a ∧ a ≤ 2*2^Nat.log 2 a :=
    ⟨Nat.pow_log_le_self _ ha.ne',by rw [← pow_succ']; exact (Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) _).le⟩
  have t := proof (w i.val) (pos i.val)
  rwa [eq] at t

def scale (j : ℕ) := 2^(j-34)
def limit (D j : ℕ) := (3^6*D)/scale j
def factor : ℕ := 2^34 * 3^6

def threshold (D q j : ℕ) := topBin D-j + if scale j < 8*q then limit D j else 0

def spend (q : ℕ) := 2^38*q^3

lemma scale_cover (j : ℕ) : 2^j ≤ 2^34 * scale j := by
  rw [scale,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma limit_bound (D j : ℕ) : 2^j * limit D j ≤ factor*D := calc
  _ ≤ 2^34 * scale j * limit D j := Nat.mul_le_mul_right _ (scale_cover j)
  _ ≤ 2^34 * (3^6*D) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  _ = _ := by unfold factor; ring

lemma depth_high (dp : 0 < D) (hj : j ∈ range (topBin D)) : topBin D-j ≤ limit D j := by
  have h : j ≤ Nat.log 2 D := Nat.le_of_lt_succ (mem_range.mp hj)
  have le : topBin D-j ≤ 2^(Nat.log 2 D-j) := by
    have bound (k : ℕ) : k+1 ≤ 2^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    unfold topBin
    exact le_trans (by omega) (bound (Nat.log 2 D-j))
  apply le.trans
  apply (Nat.le_div_iff_mul_le (show 0 < scale j by unfold scale; positivity)).mpr
  rw [scale,← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Nat.log 2 D-j+(j-34) ≤ Nat.log 2 D)).trans
    ((Nat.pow_log_le_self 2 dp.ne').trans (Nat.le_mul_of_pos_left _ (by positivity)))

omit [Fintype I] in
lemma samples_exist (both : ∀ i, Unbounded.Nonconstant (g i)) (cap : ∀ i, actual g i ≤ D)
    (hi : 34 ≤ j) : Nonempty (System (binInner g D (tag (actual g)) j) (16384*scale j)) := by
  refine ⟨fun i => Classical.choice (Spectral.pair (ordinary _) (g i.val) (by unfold scale; positivity) ?_)⟩
  have low := (band_price (fun i => Unbounded.bdeg_pos (both i)) cap i).1
  have eq : 2^j = 2^34 * scale j := by rw [scale,← pow_add,Nat.add_sub_of_le hi]
  rw [eq] at low
  change 3^12*(16384*scale j-1) < bdeg (g i.val)
  norm_num at low ⊢
  have pos : 0 < scale j := by unfold scale; positivity
  omega

/-- Only the local length and the price alternative are carried along each
monomial. Membership in the active set is used only at the very end. -/
def priceRule (D q : ℕ) (w : I → ℕ) (K : Finset (Finset I))
    (live : ∀ j, Finset (Band D (tag w) j) → Prop) (b : ℕ → ℕ) : Rule D (tag w) :=
  fun j d T => ∃ k, MinLength (localGroup K D (tag w) j) T k ∧ k ≤ limit D j ∧
    (live j T → q^2*(2^j*k) ≤ spend q*d + q^2*(2^j*threshold D q j) + 2^j*b j)

lemma price_of_layer {A : Type} {H : Finset (Finset A)} {live : Finset A → Prop}
    {T : Finset A} {d b : ℕ} (hq : 0 < q) (large : 8*q ≤ scale j)
    (a : Admissible H live q b (topBin D-j) (limit D j) (scale j/(8*q)) d T) :
    ∃ k, MinLength H T k ∧ k ≤ limit D j ∧
      (live T → q^2*(2^j*k) ≤ spend q*d + q^2*(2^j*threshold D q j) + 2^j*b) := by
  obtain ⟨k,h,p,r⟩ := a
  refine ⟨k,h,p,fun l => ?_⟩
  rcases r l with small|small|paid
  · refine le_trans ?_ (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (small.trans (Nat.le_add_right _ _)))).trans
      (Nat.le_add_left _ _)
  · rw [mul_left_comm (q^2)]
    exact (Nat.mul_le_mul_left _ small).trans (Nat.le_add_left _ _)
  let n := scale j/(8*q)
  have hn : 0 < n := Nat.div_pos large (by positivity)
  have a : scale j < 8*q*(n+1) := Nat.lt_mul_div_succ _ (by positivity)
  have s : scale j ≤ 16*q*n := by nlinarith [Nat.mul_le_mul_left (8*q) hn]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  calc
    _ ≤ q^2*((2^34 * (16*q*n))*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((scale_cover j).trans (Nat.mul_le_mul_left _ s)))
    _ = spend q * (n*k) := by unfold spend; ring
    _ ≤ _ := Nat.mul_le_mul_left _ paid

end PartialComposition.PriceQuotient
