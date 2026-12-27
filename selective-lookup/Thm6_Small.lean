module

public import Thm6_DimensionLabels
public import Thm6S_Coord
public import Thm6B_Asm
public import Lemma3Consequences

/-! # Exact unprobed lists on `b` whole addresses (Theorem 6) -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.AffineXor

open Finset Filter Real Thm6S
open scoped Classical Asymptotics Topology BigOperators

noncomputable section

variable {a M k b : ℕ}

/-- Only actual output functions are listed. No table-dependent sign correction
is needed when using a member of this list. -/
def Network.predictions (C : Network a M k) : Finset (Vec a → ZMod 2) :=
  univ.image fun y x => C.bit x y

theorem Network.exact_prediction (C : Network a M k) (y : Vec M) :
    (fun x => C.bit x y) ∈ C.predictions := mem_image.mpr ⟨y, mem_univ _, rfl⟩

theorem Network.predictions_card (C : Network a M k) :
    C.predictions.card ≤ 2 ^ (1 + L k a) := by
  obtain ⟨base, flip, label, h⟩ := C.expansion (AffineMap.id (ZMod 2) (Vec a))
  let decode (p : ZMod 2 × Label k a) (x : Vec a) := p.1 + (base x + evaluate p.2 x)
  refine le_trans (b := (univ.image decode).card) (card_le_card ?_) (card_image_le.trans ?_)
  · intro f hf
    obtain ⟨y, -, rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨(flip y, label y), mem_univ _, funext fun x => (h x y).symm⟩
  · rw [card_univ, Fintype.card_prod, ZMod.card, card_label, pow_add, pow_one]

private theorem degree_bound (k : ℕ) (hb : 0 < b) :
    1 + L k (b ^ 2) ≤ (1 + (Icc 1 k).card) * b ^ (2 * k) := by
  rw [pow_mul, add_mul, one_mul]
  refine Nat.add_le_add (Nat.one_le_pow _ _ (by positivity)) ?_
  unfold L
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun j hj => (Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_right (by positivity) (mem_Icc.mp hj).2)

/-- The logarithm is in nats, matching the description length in Lemma 3. -/
theorem predictions_log_small (k : ℕ) (C : ∀ b : ℕ, Network (b ^ 2) (2 ^ b) k) :
    (fun b => log ((C b).predictions.card : ℝ)) =o[atTop] (fun b : ℕ => (2 : ℝ)^b) := by
  let K : ℝ := (1 + ((Icc 1 k).card : ℝ)) * log 2
  have hK : 0 < K := mul_pos (by positivity) (log_pos one_lt_two)
  have hpow := (isLittleO_pow_exp_pos_mul_atTop (2 * k) (log_pos one_lt_two)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [hpow.def (div_pos hε hK), eventually_gt_atTop 0] with b h hb
  have h' : |(b : ℝ) ^ (2 * k)| ≤ ε / K * |exp (log 2 * b)| := h
  rw [abs_of_nonneg (by positivity), abs_of_pos (exp_pos _), mul_comm (log 2),
    exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at h'
  have hp : 0 < (C b).predictions.card := card_pos.mpr ⟨_, (C b).exact_prediction 0⟩
  have hp' : (1 : ℝ) ≤ (C b).predictions.card := by exact_mod_cast hp
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hp'), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ log ((2 : ℝ) ^ ((1 + (Icc 1 k).card) * b ^ (2 * k))) := by
      apply log_le_log (by positivity)
      exact_mod_cast (C b).predictions_card.trans (Nat.pow_le_pow_right (by decide)
        (degree_bound k hb))
    _ = K * (b : ℝ) ^ (2 * k) := by rw [log_pow]; push_cast; unfold K; ring
    _ ≤ K * (ε / K * 2 ^ b) := mul_le_mul_of_nonneg_left h' hK.le
    _ = ε * 2 ^ b := by field_simp

/-- Flatten the `b` words in the same order as the circuit's address layer. -/
def wholeAddress (x : Fin b → Word b) : Vec (b ^ 2) :=
  fun i => toZ (Thm6B.Xa x (i.cast (pow_two b)))

def wholeTable (g : Word b → Bool) : Vec (2 ^ b) := fun i => toZ (Thm6B.Yt g i)

namespace Network

variable (C : Network (b ^ 2) (2 ^ b) k)

def wholePredict (p : ↥C.predictions) (x : Fin b → Word b) : Bool :=
  decide (p.val (wholeAddress x) = 1)

def wholeChoice (g : Word b → Bool) : ↥C.predictions :=
  ⟨_, C.exact_prediction (wholeTable g)⟩

theorem whole_exact (g : Word b → Bool) (x : Fin b → Word b) :
    toZ (C.wholePredict (C.wholeChoice g) x) = C.bit (wholeAddress x) (wholeTable g) :=
  toZ_decide _

def wholeDomain (_ : ↥C.predictions) : Set (Fin b → Word b) := Set.univ

private theorem singleton_partition {P I A : Type} [Fintype P] [Fintype I] [Fintype A]
    (p : P) : ({p}, fun _ => p) ∈ listedPartitions (fun _ : P => (Set.univ : Set (I → A))) 0 := by
  unfold listedPartitions
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  constructor
  · intro g x; exact mem_singleton_self _
  · intro g j hj x
    obtain rfl := mem_singleton.mp hj
    exact iff_of_true (Set.mem_univ _) rfl
  · intro g; simp

theorem whole_partition (p : ↥C.predictions) :
    ({p}, fun _ => p) ∈ listedPartitions C.wholeDomain 0 :=
  singleton_partition (I := Fin b) (A := Word b) p

theorem whole_available : (listedPartitions C.wholeDomain 0).Nonempty :=
  ⟨_, C.whole_partition (C.wholeChoice (fun _ => false))⟩

end Network

/-- Lemma 3 applies even to the optimum over the exact lists. -/
theorem whole_max_tendsto (k : ℕ) (C : ∀ b : ℕ, Network (b ^ 2) (2 ^ b) k) :
    Tendsto (fun b => 𝔼 g, partitionMaximum (wholeFreeLaw b) (C b).wholeDomain
      (C b).wholePredict (C b).whole_available g) atTop (𝓝 0) := by
  refine lemma3_free_max_tendsto lemma3Lambda_pos le_rfl (fun b => (C b).wholeDomain)
    (fun b => (C b).wholePredict) (fun b => (C b).whole_available) ?_
  filter_upwards [(predictions_log_small k C).def lemma3Lambda_pos] with b hb
  rw [Fintype.card_coe]
  have hp : 0 < (C b).predictions.card := card_pos.mpr ⟨_, (C b).exact_prediction 0⟩
  rw [← log_le_iff_le_exp (by positivity)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^b)] at hb
  exact (le_abs_self _).trans hb

private theorem choice_le_max {P : Type} [Fintype P]
    (domain : P → Set (Fin b → Word b)) (predict : P → (Fin b → Word b) → Bool)
    (avail : (listedPartitions domain 0).Nonempty) (choice : (Word b → Bool) → P)
    (h : ∀ p, ({p}, fun _ => p) ∈ listedPartitions domain 0) :
    (𝔼 g, |tupleCorr (wholeFreeLaw b) (predict (choice g)) g|) ≤
      𝔼 g, partitionMaximum (wholeFreeLaw b) domain predict avail g := by
  refine expect_le_expect fun g _ => ?_
  exact Finset.le_sup' (fun r : Finset P × ((Fin b → Word b) → P) =>
    |tupleCorr (wholeFreeLaw b) (fun x => predict (r.2 x) x) g|) (h (choice g))

/-- In particular the network's actual outputs have vanishing mean absolute
conditional correlation with the parity of the `b` independent lookups. -/
theorem whole_network_tendsto (k : ℕ) (C : ∀ b : ℕ, Network (b ^ 2) (2 ^ b) k) :
    Tendsto (fun b => 𝔼 g, |tupleCorr (wholeFreeLaw b)
      (fun x => decide ((C b).bit (wholeAddress x) (wholeTable g) = 1)) g|) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => expect_nonneg fun _ _ => abs_nonneg _)
    ?_ (whole_max_tendsto k C)
  filter_upwards with b
  have h := choice_le_max (C b).wholeDomain (C b).wholePredict
    (C b).whole_available (C b).wholeChoice (C b).whole_partition
  have hexact (g : Word b → Bool) : (C b).wholePredict ((C b).wholeChoice g) =
      fun x => decide ((C b).bit (wholeAddress x) (wholeTable g) = 1) := rfl
  simp only [hexact] at h
  exact h

#print axioms Network.exact_prediction
#print axioms Network.predictions_card
#print axioms predictions_log_small
#print axioms Network.whole_exact
#print axioms Network.whole_partition
#print axioms whole_max_tendsto
#print axioms whole_network_tendsto

end

end SelectiveLookup.Thm6.AffineXor
