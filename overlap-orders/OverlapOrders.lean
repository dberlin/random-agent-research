module
public import OverlapKernel
public import Mathlib.Data.Fintype.Pi
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Overlap

variable {X Y Z I S : Type} [Fintype I] [Fintype S]

structure Family (X Y Z I : Type) where
  left : I → X → Prop
  right : I → Y → Prop
  label : I → Z
  earlier : I → I → Prop
  first : X → Y → I

namespace Family
variable (D : Family X Y Z I) {B : ℕ}

def active (x : X) (y : Y) := univ.filter fun i => D.left i x ∧ D.right i y

def rank (x : X) (y : Y) (i : I) := ((D.active x y).filter fun j => D.earlier j i).card

/-- Transitivity and comparison are required only on a common active set. -/
structure Legal (B : ℕ) : Prop where
  size : ∀ x y, (D.active x y).card ≤ B
  irrefl : ∀ x y i, i ∈ D.active x y → ¬ D.earlier i i
  total : ∀ x y i j, i ∈ D.active x y → j ∈ D.active x y → i ≠ j →
    D.earlier i j ∨ D.earlier j i
  trans : ∀ x y i j k, i ∈ D.active x y → j ∈ D.active x y → k ∈ D.active x y →
    D.earlier i j → D.earlier j k → D.earlier i k
  present : ∀ x y, D.first x y ∈ D.active x y
  least : ∀ x y i, i ∈ D.active x y → ¬ D.earlier i (D.first x y)

lemma rank_lt (h : D.Legal B) {x : X} {y : Y} {i j : I} (hi : i ∈ D.active x y)
    (hj : j ∈ D.active x y) (hij : D.earlier i j) : D.rank x y i < D.rank x y j := by
  apply card_lt_card
  have sub : ((D.active x y).filter fun k => D.earlier k i) ⊆
      ((D.active x y).filter fun k => D.earlier k j) := by
    intro k hk
    obtain ⟨a, b⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨a, h.trans x y k i j a hi hj b hij⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨i, mem_filter.mpr ⟨hi, hij⟩,
    fun hh => h.irrefl x y i hi (mem_filter.mp hh).2⟩

lemma rank_injective (h : D.Legal B) (x : X) (y : Y) :
    Set.InjOn (D.rank x y) ↑(D.active x y) := by
  intro i hi j hj he
  by_contra ne
  rcases h.total x y i j hi hj ne with e | e
  · exact (D.rank_lt h hi hj e).ne he
  · exact (D.rank_lt h hj hi e).ne he.symm

lemma first_zero (h : D.Legal B) (x : X) (y : Y) : D.rank x y (D.first x y) = 0 := by
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr (h.least x y)

lemma rank_factor (i : I) (hb : 0 < B) :
    Factor (fun x y => (D.rank x y i : ℝ) / B) ((Fintype.card I : ℝ)/B) := by
  let s := univ.filter fun j => D.earlier j i
  let R (j : I) (x : X) (y : Y) : ℝ := if D.left j x ∧ D.right j y then 1 else 0
  have h : Factor (fun x y => ∑ j ∈ s, R j x y) (∑ _j ∈ s, (1:ℝ)) := by
    apply Factor.sum
    exact fun j _ => Factor.rectangle (D.left j) (D.right j)
  have e : (fun x y => ∑ j ∈ s, R j x y) = fun x y => (D.rank x y i : ℝ) := by
    funext x y
    simp only [R, sum_boole, s, rank, active, filter_filter]
    simp only [and_comm]
  rw [e] at h
  have hl : ∑ _j ∈ s, (1:ℝ) ≤ Fintype.card I := by
    simpa using (show (s.card : ℝ) ≤ Fintype.card I by exact_mod_cast card_le_univ s)
  simpa only [div_eq_inv_mul] using (h.mono hl).scale (show 0 ≤ (B:ℝ)⁻¹ by positivity)

def weight (B l : ℕ) (x : X) (y : Y) (i : I) : ℝ := fejer l ((D.rank x y i:ℝ)/B)^2

def score (B l : ℕ) (z : Z) (x : X) (y : Y) : ℝ :=
  ∑ i ∈ D.active x y, if D.label i = z then D.weight B l x y i else 0

lemma score_nonneg (B l : ℕ) (z : Z) (x : X) (y : Y) : 0 ≤ D.score B l z x y := by
  apply sum_nonneg; intro i _; split
  · exact sq_nonneg _
  · exact le_rfl

lemma score_first (h : D.Legal B) (l : ℕ) (x : X) (y : Y) :
    1 ≤ D.score B l (D.label (D.first x y)) x y := by
  unfold score
  have hw : D.weight B l x y (D.first x y) = 1 := by
    simp [weight, D.first_zero h, fejer_zero]
  refine le_trans ?_ (single_le_sum (f := fun i =>
    if D.label i = D.label (D.first x y) then D.weight B l x y i else 0)
    (fun i _ => by split <;> first | exact sq_nonneg _ | exact le_rfl) (h.present x y))
  simp [hw]

theorem score_total [Fintype Z] (h : D.Legal B) (hb : 0 < B) {l : ℕ} {C : ℝ} (hc : 0 < C)
    (hu : C * B ≤ ((2:ℝ)^l)^2) (x : X) (y : Y) :
    ∑ z, D.score B l z x y ≤ 1 + 2/C^2 := by
  unfold score
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  let f (j : ℕ) := fejer l ((j:ℝ)/B)^2
  have hs : (D.active x y).image (D.rank x y) ⊆ range (B+1) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le ..).trans (h.size x y)))
  rw [show (∑ i ∈ D.active x y, D.weight B l x y i) =
      ∑ j ∈ (D.active x y).image (D.rank x y), f j from
        (sum_image (f := f) (D.rank_injective h x y)).symm]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => sq_nonneg _)).trans (total_bound hb hc hu)

end Family

def cost (T B l : ℕ) : ℝ := T * ((16*((T:ℝ)/B))^(2^l : ℕ))^2

theorem Family.score_factor (D : Family X Y Z I) {B : ℕ} (hb : 0 < B)
    (ht : B ≤ Fintype.card I) (l : ℕ) (z : Z) :
    Factor (D.score B l z) (cost (Fintype.card I) B l) := by
  let s := univ.filter fun i => D.label i = z
  let r := (Fintype.card I:ℝ)/B
  let W := (16*r)^(2^l : ℕ)
  let A (i : I) (x : X) (y : Y) : ℝ :=
    (if D.left i x ∧ D.right i y then 1 else 0) * D.weight B l x y i
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr (by exact_mod_cast ht)
  have h : Factor (fun x y => ∑ i ∈ s, A i x y) (∑ _i ∈ s, W^2) := by
    apply Factor.sum; intro i _
    have k := (kernel_factor (D.rank_factor i hb) hr l).2
    have hw : 0 ≤ W := by unfold W r; positivity
    have g := k.mono (show W/4 ≤ W by linarith)
    simpa only [A, Family.weight, one_mul, sq] using
      (Factor.rectangle (D.left i) (D.right i)).mul (g.mul g)
  have e : (fun x y => ∑ i ∈ s, A i x y) = D.score B l z := by
    funext x y
    simp only [s, A, Family.score, Family.active, sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [e] at h
  apply h.mono
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s) (sq_nonneg W)

variable [Fintype Z]

/-- `good x y` is the entire set of allowed answers, not a canonical choice. -/
def Solves (good : X → Y → Finset Z) (p : ℝ) (P : Z → X → Y → ℝ) : Prop :=
  (∀ z x y, 0 ≤ P z x y) ∧ (∀ x y, ∑ z, P z x y ≤ 1) ∧
  (∀ x y, p ≤ ∑ z ∈ good x y, P z x y)

structure Scheme (X Y Z I S : Type) [Fintype I] [Fintype S]
    (good : X → Y → Finset Z) (B : ℕ) (p : ℝ) where
  draw : S → ℝ
  nonneg : ∀ s, 0 ≤ draw s
  mass : ∑ s, draw s = 1
  deck : S → Family X Y Z I
  legal : ∀ s, (deck s).Legal B
  success : ∀ x y, p ≤ ∑ s, draw s *
    (if (deck s).label ((deck s).first x y) ∈ good x y then 1 else 0)

variable {good : X → Y → Finset Z} {B : ℕ} {p C : ℝ}

theorem transfer (D : Scheme X Y Z I S good B p) (hb : 0 < B) (ht : B ≤ Fintype.card I)
    (hc : 0 < C) {l : ℕ} (hu : C * B ≤ ((2:ℝ)^l)^2) :
    ∃ P, Solves good (p/(1 + 2/C^2)) P ∧ ∀ z, Factor (P z) (cost (Fintype.card I) B l) := by
  let d := 1 + 2/C^2
  have hd : 1 ≤ d := by unfold d; linarith [show 0 ≤ 2/C^2 by positivity]
  have hd' : 0 < d := by linarith
  let P (z : Z) (x : X) (y : Y) := ∑ s, (D.draw s / d) * (D.deck s).score B l z x y
  have exchange (t : Finset Z) (x : X) (y : Y) :
      ∑ z ∈ t, P z x y = ∑ s, (D.draw s / d) * ∑ z ∈ t, (D.deck s).score B l z x y := by
    unfold P; rw [sum_comm]; simp only [mul_sum]
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun z x y => sum_nonneg fun s _ => mul_nonneg (div_nonneg (D.nonneg s) hd'.le)
      ((D.deck s).score_nonneg ..)
  · intro x y; rw [exchange, ← D.mass]
    apply sum_le_sum; intro s _
    exact (mul_le_mul_of_nonneg_left ((D.deck s).score_total (D.legal s) hb hc hu x y)
      (div_nonneg (D.nonneg s) hd'.le)).trans (div_mul_cancel₀ _ hd'.ne').le
  · intro x y; rw [exchange]
    refine (div_le_div_of_nonneg_right (D.success x y) hd'.le).trans ?_
    rw [div_eq_mul_inv, sum_mul]
    apply sum_le_sum; intro s _
    rw [mul_right_comm, ← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (D.nonneg s) hd'.le)
    split
    · rename_i h
      exact ((D.deck s).score_first (D.legal s) l x y).trans
        (single_le_sum (fun z _ => (D.deck s).score_nonneg B l z x y) h)
    · exact sum_nonneg fun z _ => (D.deck s).score_nonneg B l z x y
  · intro z
    let W := cost (Fintype.card I) B l
    have h : Factor (P z) (∑ s, D.draw s * W) := by
      apply Factor.sum; intro s _
      apply (((D.deck s).score_factor hb ht l z).scale (div_nonneg (D.nonneg s) hd'.le)).mono
      exact mul_le_mul_of_nonneg_right (div_le_self (D.nonneg s) hd) (by unfold cost; positivity)
    rwa [← sum_mul, D.mass, one_mul] at h

lemma dyadic_choice (hb : 0 < B) (hc : 1 ≤ C) :
    ∃ l : ℕ, C * B ≤ ((2:ℝ)^l)^2 ∧ (2:ℝ)^l ≤ 2 * C * √B := by
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hs : 1 ≤ Real.sqrt B := by simpa using Real.sqrt_le_sqrt hb'
  have h : 1 ≤ C * √B := one_le_mul_of_one_le_of_one_le hc hs
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  refine ⟨k+1, ?_, ?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by linarith : 0 ≤ C * √B) hk'.le 2)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · rw [pow_succ]; linarith

lemma cost_log {T l : ℕ} (hb : 0 < B) (ht : B ≤ T)
    (hu : (2:ℝ)^l ≤ 2 * C * √B) :
    Real.log (2 * cost T B l) ≤ (5 + 16*C) * √B * Real.log (2*((T:ℝ)/B)) := by
  let r := (T:ℝ)/B
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hs : 1 ≤ Real.sqrt B := by simpa using Real.sqrt_le_sqrt hb'
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr (by exact_mod_cast ht)
  have hr' : 0 < r := by linarith
  have h2 : 1/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have hlog : Real.log 2 ≤ Real.log (2*r) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hpos : 0 ≤ Real.log (2*r) := by linarith
  have h16 : Real.log (16*r) ≤ 4 * Real.log (2*r) := by
    have he : 16*r = 2^3 * (2*r) := by ring
    rw [he, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num; linarith
  have hB : Real.log B ≤ 2 * √B := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt B by positivity)
    have he := Real.log_pow (Real.sqrt B) 2
    rw [Real.sq_sqrt (by positivity)] at he
    norm_num at he; linarith
  have ht' : 2*(T:ℝ) = 2*r*B := by unfold r; field_simp
  have hfront : Real.log (2*(T:ℝ)) ≤ 5 * √B * Real.log (2*r) := by
    rw [ht', Real.log_mul (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt B by positivity)
      (show 0 ≤ Real.log (2*r) - 1/2 by linarith)]
  have hback : (2:ℝ)^l * Real.log (16*r) ≤ 2*C*√B * (4*Real.log (2*r)) :=
    (mul_le_mul_of_nonneg_left h16 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
  have hT : 0 < T := hb.trans_le ht
  change Real.log (2 * ((T:ℝ) * ((16*r)^(2^l : ℕ))^2)) ≤
    (5 + 16*C) * √B * Real.log (2*r)
  rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- Only the application-specific lower bound is supplied by the caller. -/
theorem overlap_bound (D : Scheme X Y Z I S good B p) (hb : 0 < B) (ht : B ≤ Fintype.card I)
    (hc : 1 ≤ C) {L : ℝ}
    (hard : ∀ P W, 0 < W → Solves good (p/(1 + 2/C^2)) P →
      (∀ z, Factor (P z) W) → L ≤ Real.log (2*W)) :
    L ≤ (5 + 16*C) * √B * Real.log (2*((Fintype.card I:ℝ)/B)) := by
  obtain ⟨l, low, high⟩ := dyadic_choice hb hc
  obtain ⟨P, ok, bound⟩ := transfer D hb ht (by linarith : 0 < C) low
  have hT : 0 < Fintype.card I := hb.trans_le ht
  exact (hard P _ (by unfold cost; positivity) ok bound).trans (cost_log hb ht high)

theorem margin (hp : 1/2 < p) : ∃ C : ℝ, 1 ≤ C ∧ 1/2 < p/(1 + 2/C^2) := by
  let C := 1 + 1/(p-1/2)
  have h : 0 < p-1/2 := by linarith
  have hc : 1 ≤ C := by unfold C; linarith [show 0 < 1/(p-1/2) by positivity]
  refine ⟨C, hc, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  have he : (p-1/2)*C = (p-1/2) + 1 := by
    unfold C; rw [mul_add, mul_one, mul_div_cancel₀ _ h.ne']
  have hk : 1/C^2 < p-1/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show C ≤ C^2 by nlinarith) h.le]
  rw [show 1/2 * (1 + 2/C^2) = 1/2 + 1/C^2 by ring]
  linarith

abbrev Word (n : ℕ) := Fin (n+1) → Bool
abbrev Share (n : ℕ) := Fin (2^n) → Word n

def missing (n : ℕ) (x y : Share n) : Finset (Word n) :=
  univ.filter fun z => ∀ i, z ≠ fun b => Bool.xor (x i b) (y i b)

/-- Equation (5), stated for any common bound on the balanced factorization costs. -/
def AnswerHardness : Prop :=
  ∀ s : ℝ, 1/2 < s → s < 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ P W, 0 < W → Solves (missing n) s P → (∀ z, Factor (P z) W) →
      c * Real.sqrt (2^n) ≤ Real.log (2*W)

/-- The constants are independent of the input length, seed set, and order parameters. -/
theorem xor_overlap (hard : AnswerHardness) (hp : 1/2 < p) (hp' : p ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T B : ℕ) (S : Type) [Fintype S],
      0 < B → B ≤ T → Scheme (Share n) (Share n) (Word n) (Fin T) S (missing n) B p →
      a * Real.sqrt (2^n) ≤ Real.sqrt B * Real.log (2*((T:ℝ)/B)) := by
  obtain ⟨C, hc, hs⟩ := margin hp
  have hc' : 0 < C := by linarith
  have hs' : p/(1 + 2/C^2) < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [show 0 < 2/C^2 by positivity])
  obtain ⟨c, hpos, n₀, lower⟩ := hard _ hs hs'
  refine ⟨c/(5 + 16*C), by positivity, n₀, ?_⟩
  intro n hn T B S _ hb ht D
  have h := overlap_bound D hb (by simpa using ht) hc (lower n hn)
  rw [Fintype.card_fin] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

#print axioms overlap_bound
#print axioms xor_overlap

end Overlap
