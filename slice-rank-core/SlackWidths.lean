module

public import JointRestoreRead
public import JointLog
public import SlackNestGrid

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack.Widths
open Joint Finset Module

variable {q n e : ℕ}

/-- The factors of `Joint.restoredCost`, in zero-based order. -/
def raw (q n i : ℕ) := width q (n^n) i + q

def tail (q n : ℕ) := ∏ i ∈ Ico 3 n, raw q n i

def high (q n : ℕ) := raw q n 2 * tail q n

def scale (n : ℕ) := 4*n^n + 1

/-- A common cap for either low side, covering also the two `2q` sides. -/
def low (q n : ℕ) := scale n * q

def columns (q e : ℕ) := JointKernel.rounds q (min e q) + min e q

def root (q e : ℕ) := 1 + Nat.sqrt (min e q)

def ell (q e : ℕ) := 1 + 2 * root q e

def boundary (q n e : ℕ) := n * ((ell q e + 1)*q) * low q n ^ 2 * tail q n

def remote (q n : ℕ) := q * (low q n * tail q n)

def neither (q n : ℕ) := q * high q n + remote q n

def one (q n e : ℕ) := low q n * (columns q e * high q n + remote q n)

/-- Both allowed costs just the boundary. The other three cases are included
unconditionally: neither allowed, only the first, and only the second. -/
def cost (q n e : ℕ) := n.factorial * (boundary q n e + neither q n + 2 * one q n e)

def factor (n : ℕ) := 4*n*scale n^2 + 2*scale n + 2*(4*scale n^2 + scale n^2)

def constant (n : ℕ) := 4 * factor n * n.factorial * (8 * (n^n)^2)^twicePower n

/-- The logarithmic part is the exact ceiling for positive excess, and
`JointKernel.rounds` pads the zero-excess case by one unused test. -/
theorem columns_eq (q e : ℕ) : columns q e =
    max 1 (Nat.clog 2 (1 + (q - min e q))) + min e q := by
  unfold columns JointKernel.rounds
  generalize q - min e q = m
  congr 1
  apply le_antisymm
  · by_cases h : m = 0
    · simp [h]
    exact le_max_of_le_right ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      ((Nat.pow_log_le_self 2 h).trans_lt (by omega)))
  · apply max_le (by omega)
    exact Nat.clog_le_of_le_pow (by rw [add_comm]; exact Nat.lt_pow_succ_log_self (by decide) m)

theorem columns_mono {m : ℕ} (hm : m ≤ q) (e : ℕ) :
    JointKernel.rounds m (min e q) + min e q ≤ columns q e :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le_sub_right hm _)) _) _

theorem root_spec (q e : ℕ) : min e q < root q e * root q e ∧
    root q e ^ 2 ≤ 4 * (1 + min e q) ∧ ell q e = 3 + 2 * Nat.sqrt (min e q) := by
  refine ⟨?_,?_,by unfold ell root; omega⟩
  · rw [root, add_comm, ← pow_two]; exact Nat.lt_succ_sqrt' _
  · unfold root
    rw [add_sq, pow_two (Nat.sqrt _)]
    have := Nat.sqrt_le (min e q)
    have := Nat.sqrt_le_self (min e q)
    omega

/-- The square-root of the slack pays for the additive tail of the
one-sided tests. This estimate also works at the smallest grid point. -/
theorem columns_le (hq : 0 < q) (e : ℕ) : columns q e ≤ 4 * Nat.sqrt q * root q e := by
  have log : Nat.log 2 q + 1 ≤ 2 * Nat.sqrt q := by
    let k := Nat.log 2 q / 2
    have h : k+1 ≤ Nat.sqrt q := by
      apply Nat.le_sqrt.mpr
      calc
        _ ≤ 2^k * 2^k := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
        _ ≤ 2^(Nat.log 2 q) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
        _ ≤ q := Nat.pow_log_le_self _ hq.ne'
    unfold k at h
    omega
  have hr : root q e ≤ 2 * Nat.sqrt q := by
    have := Nat.sqrt_pos.mpr hq
    have := Nat.sqrt_le_sqrt (min_le_right e q)
    unfold root; omega
  have he := (root_spec q e).1.le.trans (Nat.mul_le_mul_right _ hr)
  have hl := ((Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le q (min e q))) 1).trans
    log).trans (Nat.le_mul_of_pos_right _ (show 0 < root q e by unfold root; omega))
  unfold columns JointKernel.rounds
  rw [mul_assoc] at he hl ⊢
  omega

theorem raw_low (q n : ℕ) : raw q n 1 = low q n := by
  simp only [raw, width, height, limit, low, scale]; ring

theorem raw_high (q n : ℕ) : raw q n 2 = 4 * q * n^n * Nat.sqrt q + q := rfl

theorem low_le_high (hq : 0 < q) (n : ℕ) : low q n ≤ raw q n 2 := by
  rw [raw_high, low, scale, add_mul, one_mul, mul_right_comm 4]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hq)) _

theorem high_le (hq : 0 < q) (n : ℕ) : high q n ≤ low q n * Nat.sqrt q * tail q n := by
  unfold high
  apply Nat.mul_le_mul_right
  rw [raw_high,low,scale]
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hq)) _).trans_eq (by ring)

theorem restored_eq (hn : 3 ≤ n) (q : ℕ) : restoredCost q n =
    n.factorial * (raw q n 0 * raw q n 1 * high q n) := by
  change n.factorial * (∏ i ∈ range n, raw q n i) = _
  rw [← prod_range_mul_prod_Ico _ hn]
  simp only [prod_range_succ,prod_range_zero,one_mul,high,tail,mul_assoc]

private theorem orientation_le (hq : 0 < q) (n e : ℕ) :
    boundary q n e + neither q n + 2 * one q n e ≤
      factor n * q^3 * tail q n * root q e := by
  have hr : 1 ≤ root q e := by unfold root; omega
  have hb : boundary q n e ≤ 4*n*scale n^2 * q^3 * tail q n * root q e := by
    have he : ell q e + 1 ≤ 4 * root q e := by unfold ell; omega
    unfold boundary
    calc
      _ ≤ n * ((4 * root q e)*q) * low q n ^ 2 * tail q n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)))
      _ = _ := by unfold low; ring
  have hn : neither q n ≤ 2*scale n * q^3 * tail q n * root q e := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ hr)
    have hh := (high_le hq n).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sqrt_le_self q)))
    apply (Nat.add_le_add (Nat.mul_le_mul_left q hh) (Nat.le_mul_of_pos_right (remote q n) hq)).trans_eq
    unfold remote low; ring
  have ho : one q n e ≤ (4*scale n^2 + scale n^2) * q^3 * tail q n * root q e := by
    have step : columns q e * high q n ≤ 4 * root q e * q * low q n * tail q n := by
      calc
        _ ≤ 4 * Nat.sqrt q * root q e * (low q n * Nat.sqrt q * tail q n) :=
          Nat.mul_le_mul (columns_le hq e) (high_le hq n)
        _ = 4 * root q e * (Nat.sqrt q * Nat.sqrt q) * low q n * tail q n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sqrt_le q)))
    apply (Nat.mul_le_mul_left (low q n) (Nat.add_le_add step (Nat.le_mul_of_pos_right (remote q n) hr))).trans_eq
    unfold remote low; ring
  apply (Nat.add_le_add (Nat.add_le_add hb hn) (Nat.mul_le_mul_left 2 ho)).trans_eq
  unfold factor; ring

private theorem saved (hn : 3 ≤ n) :
    n.factorial * (q^3 * tail q n) * Nat.sqrt q ≤ restoredCost q n := by
  rw [restored_eq hn]
  have h : q * Nat.sqrt q ≤ raw q n 2 := by
    rw [raw_high]
    apply le_add_right
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left q (by decide : 0 < 4)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  calc
    _ = n.factorial * (q * q * (q * Nat.sqrt q * tail q n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)) (Nat.mul_le_mul_right _ h))

theorem cost_sq (hn : 3 ≤ n) (q e : ℕ) :
    cost q n e ^ 2 ≤ constant n ^ 2 * q ^ (twicePower n - 1) * (1 + min e q) := by
  by_cases hq : 0 < q
  · have hq' : q ≤ (2 * Nat.sqrt q)^2 := by
      have := Nat.sqrt_pos.mpr hq
      exact (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left (by omega) _)
    have hcost : cost q n e * Nat.sqrt q ≤ factor n * restoredCost q n * root q e := by
      calc
        _ ≤ n.factorial * (factor n * q^3 * tail q n * root q e) * Nat.sqrt q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (orientation_le hq n e))
        _ = factor n * (n.factorial * (q^3 * tail q n) * Nat.sqrt q) * root q e := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (saved hn))
    have pos : 0 < twicePower n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm,twicePower]; omega
    let A := (8 * (n^n)^2)^twicePower n
    have ha : A ≤ A^2 := by
      have : 0 < n := by omega
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by unfold A; positivity)
    have base : restoredCost q n ^ 2 ≤ n.factorial ^ 2 * (A^2 * q^twicePower n) := by
      apply (restoredCost_sharp hq (by omega : 2 ≤ n)).trans
      rw [mul_pow (8 * (n^n)^2)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      _ ≤ cost q n e ^ 2 * (2 * Nat.sqrt q)^2 := Nat.mul_le_mul_left _ hq'
      _ = 4 * (cost q n e * Nat.sqrt q)^2 := by ring
      _ ≤ 4 * (factor n * restoredCost q n * root q e)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcost 2)
      _ ≤ 4 * (factor n ^ 2 * (n.factorial ^ 2 * (A^2 * q^twicePower n)) * (4 * (1 + min e q))) := by
        rw [mul_pow, mul_pow (factor n)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ base) (root_spec q e).2.1)
      _ = _ := by
        rw [show q^twicePower n = q^(twicePower n-1) * q by rw [← pow_succ, Nat.sub_add_cancel pos]]
        unfold A constant; ring
  · simp [Nat.eq_zero_of_not_pos hq,cost,boundary,neither,one,remote,low]

/-- The intrinsic `SlackNestGrid` budget before either predecessor is added. -/
theorem cost_le_weight (hn : 3 ≤ n) (s : ℕ) {i j : ℕ} (hji : j ≤ i) :
    s * cost (16^i) n (16^j-1) ≤ weight n s (constant n) i j := by
  have hj : 16^j ≤ (16:ℕ)^i := Nat.pow_le_pow_right (by decide) hji
  have hp : 0 < (16:ℕ)^j := by positivity
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [weight_sq, mul_pow]
  apply (Nat.mul_le_mul_left (s^2) (cost_sq hn (16^i) (16^j-1))).trans_eq
  rw [show 1 + min (16^j-1) (16^i) = 16^j by omega]; ring

/-- Nominal side before clipping. A high side is never widened. -/
def cap (q n i : ℕ) := if i < 2 then low q n else raw q n i

theorem low_twice (hn : 3 ≤ n) (q : ℕ) : 2*q ≤ low q n := by
  have : 0 < n^n := pow_pos (by omega) _
  exact Nat.mul_le_mul_right _ (show 2 ≤ 4*n^n + 1 by omega)

theorem raw_le_cap (hn : 3 ≤ n) (q i : ℕ) : raw q n i ≤ cap q n i := by
  match i with
  | 0 =>
    change Nat.sqrt q + q ≤ low q n
    have := Nat.sqrt_le_self q
    exact le_trans (by omega : Nat.sqrt q + q ≤ 2*q) (low_twice hn q)
  | 1 => exact (raw_low q n).le
  | i+2 => simp [cap]

theorem paper_le_cap (hn : 3 ≤ n) (q i : ℕ) :
    (if i < 2 then 2*q else raw q n i) ≤ cap q n i := by
  unfold cap
  split
  · exact low_twice hn q
  · exact le_rfl

private theorem high_side (hn : 3 ≤ n) (hq : 0 < q) {i : ℕ} (hi : 2 ≤ i) :
    raw q n 2 ≤ cap q n i := by
  rw [cap, ite_eq_right (not_lt.mpr hi)]
  exact Nat.add_le_add_right (monotone_width hq (pow_pos (by omega) _) hi) _

private theorem cap_min (hn : 3 ≤ n) (hq : 0 < q) (i : ℕ) : low q n ≤ cap q n i := by
  by_cases h : i < 2
  · simp [cap,h]
  exact (low_le_high hq n).trans (high_side hn hq (le_of_not_gt h))

section Geometry
open Classical
variable {I : Type} [Fintype I] [DecidableEq I] {σ : I ≃ Fin n}
    {X : I → Type} [∀ i, Fintype (X i)]

/-- No lower bound is imposed on actual sides; even an empty axis is legal. -/
def Fits (q : ℕ) (σ : I ≃ Fin n) (X : I → Type) [∀ i, Fintype (X i)] : Prop :=
  ∀ i, Fintype.card (X i) ≤ cap q n (σ i).val

abbrev Free (X : I → Type) (D : Finset I) := ∀ i : ↥D, X i.val

def highs (σ : I ≃ Fin n) := univ.filter fun i => 2 ≤ (σ i).val

omit [DecidableEq I] in
theorem cap_prod (hn : 3 ≤ n) (q : ℕ) (σ : I ≃ Fin n) :
    ∏ i, cap q n (σ i).val = low q n ^ 2 * high q n := by
  rw [Equiv.prod_comp σ (fun i : Fin n => cap q n i.val), ← Finset.prod_range (cap q n),
    ← prod_range_mul_prod_Ico _ hn]
  have h : ∏ i ∈ Ico 3 n, cap q n i = tail q n := by
    refine prod_congr rfl fun i hi => ?_
    exact ite_eq_right (by have := (mem_Ico.mp hi).1; omega)
  rw [h]
  simp only [prod_range_succ,prod_range_zero,one_mul,high,pow_two,mul_assoc]
  rfl

/-- Cancel only nominal widths. Cancelling actual widths would give an
incorrect inference when one of the two omitted axes is short. -/
private theorem omit_axes (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X)
    (D S : Finset I) (dis : Disjoint D S) :
    Fintype.card (Free X D) * (∏ i ∈ S, cap q n (σ i).val) ≤ low q n ^ 2 * high q n := by
  have h : Fintype.card (Free X D) ≤ ∏ i ∈ D, cap q n (σ i).val := by
    rw [Fintype.card_pi, Finset.prod_coe_sort D (fun i => Fintype.card (X i))]
    exact prod_le_prod fun i _ => fit i
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← prod_union dis, ← cap_prod hn q σ]
  apply prod_le_prod_of_subset_of_one_le (subset_univ _)
  exact fun i _ _ => (show 0 < low q n from by unfold low scale; positivity).trans_le (cap_min hn hq _)

theorem high_volume (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X) :
    Fintype.card (Free X (highs σ)) ≤ high q n := by
  let a := σ.symm ⟨0,by omega⟩
  let b := σ.symm ⟨1,by omega⟩
  have ha : (σ a).val = 0 := by simp [a]
  have hb : (σ b).val = 1 := by simp [b]
  have ne : a ≠ b := by intro eq; rw [eq,hb] at ha; contradiction
  have dis : Disjoint (highs σ) {a,b} := by
    rw [disjoint_left]
    intro i hi hi'
    have := (mem_filter.mp hi).2
    rcases mem_insert.mp hi' with rfl | h
    · omega
    · rw [mem_singleton.mp h,hb] at this; omega
  have p := omit_axes hn hq fit _ _ dis
  rw [prod_pair ne, ha, hb, show cap q n 0 * cap q n 1 = low q n ^ 2 by rw [pow_two]; rfl,
    mul_comm] at p
  exact Nat.le_of_mul_le_mul_left p (by unfold low scale; positivity)

theorem erase_high (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X) {a : I}
    (ha : 2 ≤ (σ a).val) : Fintype.card (Free X (univ.erase a)) ≤ low q n ^ 2 * tail q n := by
  have p := omit_axes hn hq fit (univ.erase a) {a} (by simp)
  rw [prod_singleton,high] at p
  apply Nat.le_of_mul_le_mul_right _ (show 0 < raw q n 2 by unfold raw; omega)
  exact (Nat.mul_le_mul_left _ (high_side hn hq ha)).trans (p.trans_eq (by ring))

/-- The generator has free axes `D`. At least two axes are fixed and one
of them is high. The other can be either low or high. -/
theorem free_volume (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X) {D : Finset I}
    (two : D.card + 2 ≤ n) (fixed : ∃ a, a ∉ D ∧ 2 ≤ (σ a).val) :
    Fintype.card (Free X D) ≤ low q n * tail q n := by
  obtain ⟨a,ha,highA⟩ := fixed
  have small : (insert a D).card < (univ : Finset I).card := by
    rw [card_insert_of_notMem ha,card_univ,Fintype.card_congr σ,Fintype.card_fin]; omega
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card small
  have ne : a ≠ b := by intro eq; exact hb (eq ▸ mem_insert_self _ _)
  have dis : Disjoint D {a,b} := by
    simpa only [disjoint_insert_right, disjoint_singleton_right] using
      And.intro ha (show b ∉ D from fun h => hb (mem_insert_of_mem h))
  have p := omit_axes hn hq fit D {a,b} dis
  rw [prod_pair ne,high] at p
  apply Nat.le_of_mul_le_mul_right _ (show 0 < raw q n 2 * low q n by unfold raw low scale; positivity)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (high_side hn hq highA) (cap_min hn hq _))).trans
    (p.trans_eq (by ring))

/-- All raw tuples in the union of the retained strips, counted without
multiplicity. Each strip may use any initial portion of its indicated cap. -/
theorem boundary_card (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X)
    (B : ∀ i, Finset (X i)) (strip : ∀ i, (B i).card ≤ (ell q e + 1)*q)
    (onlyHigh : ∀ i, (B i).Nonempty → 2 ≤ (σ i).val) :
    Fintype.card {x : ∀ i, X i // ∃ i, x i ∈ B i} ≤ boundary q n e := by
  let Y := {x : ∀ i, X i // ∃ i, x i ∈ B i}
  let Z (i : I) := ↥(B i) × Free X (univ.erase i)
  let pick (x : Y) := x.property.choose
  let f : Y → Σ i, Z i := fun x =>
    ⟨pick x,⟨x.val (pick x),x.property.choose_spec⟩,fun j => x.val j⟩
  let readBack (z : Σ i, Z i) (i : I) : X i :=
    if h : i = z.1 then h.symm ▸ z.2.1.val else z.2.2 ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  have back (x : Y) : readBack (f x) = x.val := by
    funext i
    simp only [readBack,f]
    split
    · rename_i eq; subst i; rfl
    · rfl
  apply (Fintype.card_le_of_injective f (fun x y h => Subtype.ext
    ((back x).symm.trans ((congrArg readBack h).trans (back y))))).trans
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : I, ((ell q e + 1)*q) * (low q n ^ 2 * tail q n) := by
      apply sum_le_sum
      intro i _
      unfold Z
      rw [Fintype.card_prod, Fintype.card_coe]
      by_cases h : (B i).Nonempty
      · exact Nat.mul_le_mul (strip i) (erase_high hn hq fit (onlyHigh i h))
      · simp [not_nonempty_iff_eq_empty.mp h]
    _ = boundary q n e := by
      rw [sum_const,card_univ,Fintype.card_congr σ,Fintype.card_fin,smul_eq_mul,boundary]; ring

variable {K J : Type} [Field K] [Fintype J]

/-- The actual multiplication map, with independent coefficients on the
free tuples of each generator. -/
def generate (D : J → Finset I) (g : J → (∀ i, X i) → K) :
    ((Σ j, Free X (D j)) → K) →ₗ[K] ((∀ i, X i) → K) where
  toFun u x := ∑ j, g j x * u ⟨j,fun i => x i⟩
  map_add' u v := by funext x; simp [mul_add,sum_add_distrib]
  map_smul' c u := by funext x; simp [mul_sum,mul_left_comm]

/-- A single generator times all multipliers, including after an arbitrary
linear quotient or further restriction of the table. -/
theorem generator_dimension (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X)
    (D : Finset I) (g : (∀ i, X i) → K) (two : D.card + 2 ≤ n)
    (fixed : ∃ a, a ∉ D ∧ 2 ≤ (σ a).val)
    {V : Type} [AddCommGroup V] [Module K V] (P : ((∀ i, X i) → K) →ₗ[K] V) :
    finrank K ((generate (fun _ : Unit => D) (fun _ => g)).range.map P) ≤ low q n * tail q n := by
  apply (Submodule.finrank_map_le _ _).trans
  apply (generate _ _).finrank_range_le.trans
  rw [finrank_pi,Fintype.card_sigma,Fintype.sum_unique]
  exact free_volume hn hq fit two fixed

theorem remote_dimension (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X)
    (D : J → Finset I) (g : J → (∀ i, X i) → K) (count : Fintype.card J ≤ q)
    (two : ∀ j, (D j).card + 2 ≤ n) (fixed : ∀ j, ∃ a, a ∉ D j ∧ 2 ≤ (σ a).val) :
    finrank K (generate D g).range ≤ remote q n := by
  apply (generate D g).finrank_range_le.trans
  rw [finrank_pi,Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : J, low q n * tail q n :=
      sum_le_sum fun j _ => free_volume hn hq fit (two j) (fixed j)
    _ ≤ remote q n := by
      rw [sum_const,card_univ,smul_eq_mul]; exact Nat.mul_le_mul_right _ count

theorem pair_dimension (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X)
    (g : J → (∀ i, X i) → K) (count : Fintype.card J ≤ q) :
    finrank K (generate (fun _ => highs σ) g).range ≤ q * high q n := by
  apply (generate _ g).finrank_range_le.trans
  rw [finrank_pi,Fintype.card_sigma,sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul count (high_volume hn hq fit)

theorem neither_dimension (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X)
    {L : Type} [Fintype L] (w : L → (∀ i, X i) → K) (localCount : Fintype.card L ≤ q)
    (D : J → Finset I) (g : J → (∀ i, X i) → K) (count : Fintype.card J ≤ q)
    (two : ∀ j, (D j).card + 2 ≤ n) (fixed : ∀ j, ∃ a, a ∉ D j ∧ 2 ≤ (σ a).val) :
    finrank K ((generate (fun _ => highs σ) w).range ⊔ (generate D g).range :
      Submodule K ((∀ i, X i) → K)) ≤ neither q n := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (generate (fun _ => highs σ) w).range (generate D g).range
  exact ((Nat.le_add_right _ _).trans_eq h).trans (Nat.add_le_add
    (pair_dimension hn hq fit w localCount) (remote_dimension hn hq fit D g count two fixed))

/-- Pay for the retained columns and for the fresh generic tests on the
complement, in either choice of the allowed low axis. -/
theorem one_card (hn : 3 ≤ n) (hq : 0 < q) (fit : Fits q σ X) {a : I} (ha : (σ a).val < 2)
    {Y : Type} [Fintype Y] (hy : Fintype.card Y ≤ columns q e) :
    Fintype.card (X a × ((Y × Free X (highs σ)) ⊕ Fin (remote q n))) ≤ one q n e := by
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have hx := fit a
  rw [cap,ite_eq_left ha] at hx
  exact Nat.mul_le_mul hx (Nat.add_le_add_right (Nat.mul_le_mul hy (high_volume hn hq fit)) _)

end Geometry

/-- Output type for a single permutation. No further tests are needed for
the both-allowed case, whose contractions use the shared boundary. -/
abbrev Orientation (q n : ℕ) (B X Y : Type) := B ⊕ Fin (neither q n) ⊕ X ⊕ Y

theorem all_orientations {B X Y : Equiv.Perm (Fin n) → Type}
    [∀ σ, Fintype (B σ)] [∀ σ, Fintype (X σ)] [∀ σ, Fintype (Y σ)]
    (hb : ∀ σ, Fintype.card (B σ) ≤ boundary q n e)
    (hx : ∀ σ, Fintype.card (X σ) ≤ one q n e)
    (hy : ∀ σ, Fintype.card (Y σ) ≤ one q n e) :
    Fintype.card (Σ σ, Orientation q n (B σ) (X σ) (Y σ)) ≤ cost q n e := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), (boundary q n e + neither q n + 2 * one q n e) := by
      apply sum_le_sum
      intro σ _
      simp only [Orientation,Fintype.card_sum,Fintype.card_fin]
      have := hb σ
      have := hx σ
      have := hy σ
      omega
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul,cost]

section Clipped

/-- `m` lists the physical lengths; `w` is the nominal width in each
ordered position. Orientations permute widths, not physical lengths. -/
abbrev Letter (w : ℕ → ℕ) (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (a : Fin n) :=
  Fin (min (m a) (w (σ a).val))

def strip (q e : ℕ) (w : ℕ → ℕ) (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    Finset (Letter w m σ a) :=
  univ.filter fun x => 2 ≤ (σ a).val ∧ x.val < (ell q e + 1) * q

abbrev Edge (q e : ℕ) (w : ℕ → ℕ) (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :=
  {x : ∀ a, Letter w m σ a // ∃ a, x a ∈ strip q e w m σ a}

abbrev Single (q e : ℕ) (w : ℕ → ℕ) (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (a b : Fin n) :=
  Letter w m σ a × ((Fin (min (columns q e) (Fintype.card (Letter w m σ b))) ×
    Free (Letter w m σ) (highs σ)) ⊕ Fin (remote q n))

abbrev Output (hn : 3 ≤ n) (q e : ℕ) (w : ℕ → ℕ) (m : Fin n → ℕ) :=
  Σ σ : Equiv.Perm (Fin n), Orientation q n (Edge q e w m σ)
    (Single q e w m σ (σ.symm ⟨0,by omega⟩) (σ.symm ⟨1,by omega⟩))
    (Single q e w m σ (σ.symm ⟨1,by omega⟩) (σ.symm ⟨0,by omega⟩))

theorem clipped_fits {w : ℕ → ℕ} (hw : ∀ i, w i ≤ cap q n i)
    (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Fits q σ (Letter w m σ) := by
  intro a
  change Fintype.card (Fin (min (m a) (w (σ a).val))) ≤ _
  rw [Fintype.card_fin]
  exact (min_le_right _ _).trans (hw _)

/-- An actual finite index set for the whole probe. The same estimate
covers either the restored factors or the sharpened paper widths. -/
theorem output_card (hn : 3 ≤ n) (hq : 0 < q) (e : ℕ)
    {w : ℕ → ℕ} (hw : ∀ i, w i ≤ cap q n i) (m : Fin n → ℕ) :
    Fintype.card (Output hn q e w m) ≤ cost q n e := by
  refine all_orientations (fun σ => ?_) (fun σ => ?_) (fun σ => ?_)
  · refine le_trans ?_ (boundary_card (e := e) hn hq (clipped_fits hw m σ) (strip q e w m σ) ?_ ?_)
    · apply le_of_eq
      exact congrArg (@Fintype.card (Edge q e w m σ)) (Subsingleton.elim _ _)
    · intro a
      rw [← card_range ((ell q e + 1)*q)]
      exact card_le_card_of_injOn Fin.val
        (fun _ h => mem_range.mpr (mem_filter.mp h).2.2) Fin.val_injective.injOn
    · rintro a ⟨x,hx⟩
      exact (mem_filter.mp hx).2.1
  · apply one_card hn hq (clipped_fits hw m σ) (by simp)
    rw [Fintype.card_fin]; exact min_le_left _ _
  · apply one_card hn hq (clipped_fits hw m σ) (by simp)
    rw [Fintype.card_fin]; exact min_le_left _ _

theorem raw_output_sq (hn : 3 ≤ n) (hq : 0 < q) (e : ℕ) (m : Fin n → ℕ) :
    Fintype.card (Output hn q e (raw q n) m) ^ 2 ≤
      constant n ^ 2 * q ^ (twicePower n - 1) * (1 + min e q) :=
  (Nat.pow_le_pow_left (output_card hn hq e (raw_le_cap hn q) m) 2).trans (cost_sq hn q e)

end Clipped

#check output_card
#print axioms output_card
#check raw_output_sq
#print axioms raw_output_sq
#check high_volume
#print axioms high_volume
#check free_volume
#print axioms free_volume
#check boundary_card
#print axioms boundary_card
#check generator_dimension
#print axioms generator_dimension
#check remote_dimension
#print axioms remote_dimension
#check neither_dimension
#print axioms neither_dimension
#check one_card
#print axioms one_card
#check all_orientations
#print axioms all_orientations
#check cost_le_weight
#print axioms cost_le_weight
#check columns_eq
#print axioms columns_eq
#check root_spec
#print axioms root_spec
#check cost_sq
#print axioms cost_sq
end SliceCore.Block.Rectangular.Slack.Widths
