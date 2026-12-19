module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

section Partition
variable {X G Y : Type*} [Fintype X] [DecidableEq G] [DecidableEq Y]

/-- Unnormalized mass at a pushforward atom. -/
def cell (w : X → ℝ) (g : X → G) (a : G) : ℝ := ∑ x with g x = a, w x

lemma le_cell (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : X → G) (x : X) :
    w x ≤ cell w g (g x) :=
  single_le_sum (f := w) (fun y _ => hw y) (mem_filter.mpr ⟨mem_univ x, rfl⟩)

/-- Each different observed value contributes at most one unit of reciprocal mass. -/
private lemma reciprocal_sum (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (f : X → Y) (s : Finset X) :
    ∑ x ∈ s, w x * (cell w f (f x))⁻¹ ≤ ((s.image f).card : ℝ) := by
  have h : ∀ x ∈ s, f x ∈ s.image f := fun x hx => mem_image_of_mem f hx
  rw [← sum_fiberwise_of_maps_to h]
  calc
    _ ≤ ∑ _y ∈ s.image f, (1 : ℝ) := by
      refine sum_le_sum fun y _ => ?_
      have hsub : (s.filter fun x => f x = y) ⊆ (univ.filter fun x => f x = y) :=
        fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
      calc
        _ = (∑ x ∈ s with f x = y, w x) * (cell w f y)⁻¹ := by
          rw [sum_mul]
          exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
        _ ≤ 1 := mul_inv_le_one_of_le₀
          (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x)
          (sum_nonneg fun x _ => hw x)
    _ = _ := by simp

/-- A finite log-sum inequality with side information. In group `a`, at most `K a`
observations are possible. The actual observation probability uses *all* groups.
Neither normalization nor full support of the input weights is required. -/
theorem partition_log_bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : X → G) (f : X → Y)
    (K : G → ℕ) (hK : ∀ a, ((univ.filter fun x => g x = a).image f).card ≤ K a) :
    (∑ x, w x * Real.log (cell w g (g x) / K (g x))) ≤
      ∑ x, w x * Real.log (cell w f (f x)) := by
  have h : ∀ x ∈ (univ : Finset X), g x ∈ univ.image g := fun x hx => mem_image_of_mem g hx
  rw [← sum_fiberwise_of_maps_to h, ← sum_fiberwise_of_maps_to h
    (fun x => w x * Real.log (cell w f (f x)))]
  refine sum_le_sum fun a ha => ?_
  let s := univ.filter fun x => g x = a
  have hs : s.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := mem_image.mp ha
    exact ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
  have hk : (0 : ℝ) < K a := by exact_mod_cast (card_pos.mpr (hs.image f)).trans_le (hK a)
  let b := cell w g a / K a
  have hb : 0 ≤ b := div_nonneg (sum_nonneg fun x _ => hw x) hk.le
  have hsum : (∑ x ∈ s, w x * (cell w f (f x))⁻¹) * b ≤ ∑ x ∈ s, w x := by
    have hc : ((s.image f).card : ℝ) ≤ K a := by exact_mod_cast hK a
    calc
      _ ≤ (K a : ℝ) * b := mul_le_mul_of_nonneg_right ((reciprocal_sum w hw f s).trans hc) hb
      _ = _ := mul_div_cancel₀ (cell w g a) hk.ne'
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  refine le_trans ?_ (sub_nonpos.mpr hsum)
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  have hxa : g x = a := (mem_filter.mp hx).2
  rw [hxa]
  rcases (hw x).eq_or_lt with hz | hp
  · simp [← hz]
  have hg : 0 < cell w g a := hxa ▸ hp.trans_le (le_cell w hw g x)
  have hf : 0 < cell w f (f x) := hp.trans_le (le_cell w hw f x)
  have hb' : 0 < b := div_pos hg hk
  have hl := Real.log_le_sub_one_of_pos (div_pos hb' hf)
  rw [Real.log_div hb'.ne' hf.ne', div_eq_mul_inv] at hl
  change w x * Real.log b - _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

end Partition

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Time (n : ℕ) := Fin (n + 1)

/-- Independent input bits. The bias may vary with the coordinate. -/
structure Source (n : ℕ) where
  w : Fin n → Bool → ℝ
  pos : ∀ i b, 0 < w i b
  norm : ∀ i, ∑ b, w i b = 1

variable {n : ℕ} (p : Source n) (m : Mask n)

def mass (x : Bits n) := ∏ i, p.w i (x i)
def expect (h : Bits n → ℝ) := ∑ x, mass p x * h x
def prob (E : Bits n → Prop) := ∑ x, if E x then mass p x else 0

lemma mass_pos (x : Bits n) : 0 < mass p x := prod_pos fun i _ => p.pos i _

lemma mass_sum : ∑ x, mass p x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum p.w]
  simp only [p.norm, prod_const_one]

lemma prob_le_one (E : Bits n → Prop) : prob p E ≤ 1 := by
  rw [← mass_sum p]
  refine sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  · exact (mass_pos p x).le

lemma cell_eq_prob {G : Type*} [DecidableEq G] (g : Bits n → G) (a : G) :
    cell (mass p) g a = prob p (fun x => g x = a) := by
  simp only [cell, sum_filter, prob]
  exact sum_congr rfl fun x _ => by by_cases h : g x = a <;> simp [h]

def Agrees (t : Time n) (x y : Bits n) : Prop := ∀ i : Fin n, i.val < t.val → x i = y i

/-- A binary causal tree need not be injective or time homogeneous. -/
def Causal (f : Bits n → Bits n) : Prop := ∀ t x y, Agrees t x y → Agrees t (f x) (f y)

def observe (f : Bits n → Bits n) (x : Bits n) : Bits n := fun i => if i ∈ m then f x i else false

/-- KL divergence from the uniform law on the revealed coordinates, in nats. -/
def divergence (f : Bits n → Bits n) :=
  expect p fun x => Real.log (cell (mass p) (observe m f) (observe m f x) * 2 ^ m.card)

def prefixMass (x : Bits n) (t : Time n) := ∏ i : Fin n with i.val < t.val, p.w i (x i)

def score (x : Bits n) (t : Time n) :=
  Real.log (prefixMass p x t) + ((m.filter fun i => i.val < t.val).card : ℝ) * Real.log 2

def Record (t : Time n) (x : Bits n) : Prop := ∀ s < t, score p m x s < score p m x t

def Survives (t : Time n) (x : Bits n) : Prop :=
  ∀ s ≥ t, score p m x s - score p m x t ≤ 0

/-- Fresh independent word; the suffix event ignores all bits strictly before `t`. -/
def survival (t : Time n) := prob p (Survives p m t)

lemma exists_first_peak (x : Bits n) : ∃ t, Record p m t x ∧ Survives p m t x := by
  let F := score p m x
  obtain ⟨u, _, hu⟩ := exists_max_image univ F univ_nonempty
  let s := univ.filter fun i => F i = F u
  have hs : s.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ u, rfl⟩⟩
  let t := s.min' hs
  have ht : F t = F u := (mem_filter.mp (min'_mem s hs)).2
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    change F i < F t
    rw [ht]
    exact lt_of_le_of_ne (hu i (mem_univ i)) fun he =>
      hi.not_ge (min'_le s i (mem_filter.mpr ⟨mem_univ i, he⟩))
  · intro i _
    exact sub_nonpos.mpr ((hu i (mem_univ i)).trans_eq ht.symm)

def tau (x : Bits n) : Time n := (exists_first_peak p m x).choose

def peak (x : Bits n) := score p m x (tau p m x)

theorem tau_eq_iff (x : Bits n) (t : Time n) :
    tau p m x = t ↔ Record p m t x ∧ Survives p m t x := by
  have ht : Record p m (tau p m x) x ∧ Survives p m (tau p m x) x :=
    (exists_first_peak p m x).choose_spec
  refine ⟨fun h => h ▸ ht, fun h => ?_⟩
  rcases lt_trichotomy (tau p m x) t with hlt | heq | hgt
  · exact False.elim ((h.1 _ hlt).not_ge (sub_nonpos.mp (ht.2 _ hlt.le)))
  · exact heq
  · exact False.elim ((ht.1 _ hgt).not_ge (sub_nonpos.mp (h.2 _ hgt.le)))

lemma score_le_peak (x : Bits n) (t : Time n) : score p m x t ≤ peak p m x := by
  obtain ⟨hr, hs⟩ := (tau_eq_iff p m x (tau p m x)).mp rfl
  rcases lt_or_ge t (tau p m x) with h | h
  · exact (hr t h).le
  · exact sub_nonpos.mp (hs t h)

lemma prob_prefix (t : Time n) (x : Bits n) :
    prob p (fun y => Agrees t y x) = prefixMass p x t := by
  let v := fun (i : Fin n) (b : Bool) => if i.val < t.val → b = x i then p.w i b else 0
  calc
    _ = ∑ y : Bits n, ∏ i, v i (y i) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [v, prod_ite_zero, mem_univ, forall_const, Agrees, mass]
      congr 1
    _ = ∏ i, ∑ b, v i b := (Fintype.prod_sum v).symm
    _ = _ := by
      rw [prefixMass, prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i.val < t.val
      · simp only [v, hi, true_implies, ite_true, sum_ite_eq', mem_univ]
      · simp only [v, hi, false_implies, ite_true, ite_false, p.norm]

private lemma score_agrees {t : Time n} {x y : Bits n} (h : Agrees t x y)
    (s : Time n) (hs : s ≤ t) : score p m x s = score p m y s := by
  have hp : prefixMass p x s = prefixMass p y s := by
    refine prod_congr rfl fun i hi => ?_
    rw [h i (lt_of_lt_of_le (mem_filter.mp hi).2 hs)]
  rw [score, score, hp]

lemma record_agrees {t : Time n} {x y : Bits n} (h : Agrees t x y) :
    Record p m t x ↔ Record p m t y := by
  unfold Record
  exact forall_congr' fun s => forall_congr' fun hs => by
    rw [score_agrees p m h s hs.le, score_agrees p m h t le_rfl]

/-- Cancellation of the log probability of the common time interval `[0,t)`. -/
lemma survives_agrees {t : Time n} {x y : Bits n}
    (h : ∀ i : Fin n, ¬i.val < t.val → x i = y i) :
    Survives p m t x ↔ Survives p m t y := by
  have hs (z : Bits n) (s : Time n) :
      Real.log (prefixMass p z s) =
      ∑ i : Fin n, if i.val < s.val then Real.log (p.w i (z i)) else 0 := by
    rw [prefixMass, Real.log_prod (fun i _ => (p.pos i (z i)).ne'), sum_filter]
  unfold Survives
  refine forall_congr' fun s => forall_congr' fun hst => ?_
  have he : score p m x s - score p m x t = score p m y s - score p m y t := by
    simp only [score, hs, add_sub_add_comm, ← sum_sub_distrib]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    by_cases hi : i.val < t.val
    · have hi' : i.val < s.val := lt_of_lt_of_le hi hst
      simp only [hi, hi', ite_true, sub_self]
    · rw [h i hi]
  rw [he]

private def splice (t : Time n) (x y : Bits n) : Bits n :=
  fun i => if i.val < t.val then x i else y i

private def exchange (t : Time n) : Equiv.Perm (Bits n × Bits n) where
  toFun z := (splice t z.1 z.2, splice t z.2 z.1)
  invFun z := (splice t z.1 z.2, splice t z.2 z.1)
  left_inv z := by ext i <;> by_cases hi : i.val < t.val <;> simp [splice, hi]
  right_inv z := by ext i <;> by_cases hi : i.val < t.val <;> simp [splice, hi]

/-- Swapping the suffixes of two independent words preserves their joint mass. -/
theorem prefix_suffix_independent (t : Time n) (A B : Bits n → Prop)
    (ha : ∀ x y, Agrees t x y → (A x ↔ A y))
    (hb : ∀ x y, (∀ i : Fin n, ¬i.val < t.val → x i = y i) → (B x ↔ B y)) :
    prob p (fun x => A x ∧ B x) = prob p A * prob p B := by
  let F := fun z : Bits n × Bits n => (if A z.1 ∧ B z.1 then mass p z.1 else 0) * mass p z.2
  calc
    _ = ∑ z, F z := by
      rw [Fintype.sum_prod_type]
      simp only [F, ← mul_sum, mass_sum, mul_one, prob]
      exact sum_congr rfl fun x _ => by congr 1
    _ = ∑ z, F (exchange t z) := (Equiv.sum_comp (exchange t) F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, prob, prob, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have hx := ha (splice t x y) x (fun i hi => by simp [splice, hi])
      have hy := hb (splice t x y) y (fun i hi => by simp [splice, hi])
      have hw : mass p (splice t x y) * mass p (splice t y x) = mass p x * mass p y := by
        simp only [mass, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i.val < t.val <;> simp [splice, hi, mul_comm]
      change (if A (splice t x y) ∧ B (splice t x y) then mass p (splice t x y) else 0) *
        mass p (splice t y x) = _
      by_cases hx' : A x <;> by_cases hy' : B y <;> simp [hx, hy, hx', hy', hw]

theorem time_factorization (t : Time n) :
    cell (mass p) (tau p m) t = prob p (Record p m t) * survival p m t := by
  rw [cell_eq_prob, show (fun x => tau p m x = t) = (fun x => Record p m t x ∧ Survives p m t x)
    from funext fun x => propext (tau_eq_iff p m x t)]
  exact prefix_suffix_independent p t _ _ (fun _ _ => record_agrees p m)
    (fun _ _ => survives_agrees p m)

def stamp (t : Time n) (x : Bits n) : Bits n := fun i => if i.val < t.val then x i else false

lemma stamp_eq (t : Time n) (x y : Bits n) : stamp t x = stamp t y ↔ Agrees t x y := by
  constructor
  · intro h i hi
    simpa [stamp, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i.val < t.val
    · simp [stamp, hi, h i hi]
    · simp [stamp, hi]

def group (x : Bits n) := (tau p m x, stamp (tau p m x) x)

lemma group_eq_iff (x y : Bits n) :
    group p m y = group p m x ↔ tau p m y = tau p m x ∧ Agrees (tau p m x) y x := by
  simp only [group, Prod.mk.injEq]
  exact and_congr_right fun h => by rw [h, stamp_eq]

/-- On a realized first-record prefix, only suffix survival remains to be tested. -/
theorem group_mass (x : Bits n) :
    cell (mass p) (group p m) (group p m x) =
      prefixMass p x (tau p m x) * survival p m (tau p m x) := by
  let t := tau p m x
  have he : (fun y => group p m y = group p m x) =
      (fun y => Agrees t y x ∧ Survives p m t y) := by
    funext y
    apply propext
    rw [group_eq_iff, tau_eq_iff]
    refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
    exact (record_agrees p m h.1).mpr ((tau_eq_iff p m x t).mp rfl).1
  rw [cell_eq_prob, he, ← prob_prefix]
  refine prefix_suffix_independent p t _ _ ?_ (fun _ _ => survives_agrees p m)
  intro y z h
  rw [← stamp_eq, ← stamp_eq, (stamp_eq t y z).mpr h]

def suffixMask (t : Time n) := m.filter fun i => ¬i.val < t.val

/-- Restriction to the revealed suffix is injective on each group's observations. -/
theorem compatible_card {f : Bits n → Bits n} (hf : Causal f) (a : Time n × Bits n) :
    ((univ.filter fun x => group p m x = a).image (observe m f)).card ≤
      2 ^ (suffixMask m a.1).card := by
  let I := suffixMask m a.1
  let restrict := fun (z : Bits n) (i : I) => z i.val
  have hp (x : Bits n) (hx : group p m x = a) : stamp a.1 x = a.2 := by
    have ht : tau p m x = a.1 := congrArg Prod.fst hx
    have hs : stamp (tau p m x) x = a.2 := congrArg Prod.snd hx
    rwa [ht] at hs
  have hcard : (univ : Finset (I → Bool)).card = 2 ^ I.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
  rw [← hcard]
  refine card_le_card_of_injOn restrict (fun _ _ => mem_univ _) ?_
  intro u hu v hv he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  have hxy := (stamp_eq a.1 x y).mp
    ((hp x (mem_filter.mp hx).2).trans (hp y (mem_filter.mp hy).2).symm)
  funext i
  by_cases hi : i ∈ m
  · by_cases ht : i.val < a.1.val
    · simp [observe, hi, hf a.1 x y hxy i ht]
    · exact congrFun he (⟨i, mem_filter.mpr ⟨hi, ht⟩⟩ : I)
  · simp [observe, hi]

lemma realized_pos {G : Type*} [DecidableEq G] (g : Bits n → G) (x : Bits n) :
    0 < cell (mass p) g (g x) :=
  (mass_pos p x).trans_le (le_cell (mass p) (fun y => (mass_pos p y).le) g x)

lemma survival_pos (x : Bits n) : 0 < survival p m (tau p m x) := by
  have hg := realized_pos p (group p m) x
  rw [group_mass] at hg
  exact (mul_pos_iff_of_pos_left (prod_pos fun i _ => p.pos i (x i) :
    0 < prefixMass p x (tau p m x))).mp hg

private lemma group_log (x : Bits n) :
    peak p m x + Real.log (survival p m (tau p m x)) =
      Real.log (cell (mass p) (group p m) (group p m x) /
        ((2 ^ (suffixMask m (group p m x).1).card : ℕ) : ℝ)) + (m.card : ℝ) * Real.log 2 := by
  let t := tau p m x
  have hp : 0 < prefixMass p x t := prod_pos fun i _ => p.pos i _
  have hs := survival_pos p m x
  have hcard : ((m.filter fun i => i.val < t.val).card : ℝ) + (suffixMask m t).card =
      (m.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := m) (fun i => i.val < t.val)
  rw [Real.log_div (realized_pos p (group p m) x).ne' (by positivity),
    group_mass, Real.log_mul hp.ne' hs.ne', Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    ← hcard]
  change Real.log (prefixMass p x t) + _ + _ =
    _ - ((suffixMask m t).card : ℝ) * Real.log 2 + _
  ring

/-- Shared-mask converse for a concrete causal binary erasure tree at every length.
No averaging over masks, channel criticality, or restrictions on the state space are needed. -/
theorem shared_mask_converse {f : Bits n → Bits n} (hf : Causal f) :
    expect p (fun x => peak p m x + Real.log (survival p m (tau p m x))) ≤ divergence p m f := by
  let K := fun a : Time n × Bits n => 2 ^ (suffixMask m a.1).card
  have h := partition_log_bound (mass p) (fun x => (mass_pos p x).le) (group p m)
    (observe m f) K (compatible_card p m hf)
  have ho (x : Bits n) :
      Real.log (cell (mass p) (observe m f) (observe m f x) * 2 ^ m.card) =
        Real.log (cell (mass p) (observe m f) (observe m f x)) + (m.card : ℝ) * Real.log 2 := by
    rw [Real.log_mul (realized_pos p (observe m f) x).ne' (by positivity), Real.log_pow]
  simp only [divergence, expect, group_log, ho, mul_add, sum_add_distrib]
  exact add_le_add h le_rfl

/-- Entropy of the first maximizing time under the input law for the given mask. -/
def timeEntropy := -expect p (fun x => Real.log (cell (mass p) (tau p m) (tau p m x)))

lemma timeEntropy_eq_sum : timeEntropy p m =
    -∑ t, cell (mass p) (tau p m) t * Real.log (cell (mass p) (tau p m) t) := by
  rw [timeEntropy, expect, ← sum_fiberwise univ (tau p m)]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [cell, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, cell]

theorem timeEntropy_le_log : timeEntropy p m ≤ Real.log (n + 1 : ℝ) := by
  have hcard (a : Unit) :
      ((univ.filter fun _ : Bits n => () = a).image (tau p m)).card ≤ n + 1 := by
    simpa only [Time, Fintype.card_fin] using
      card_le_univ ((univ.filter fun _ : Bits n => () = a).image (tau p m))
  have h := partition_log_bound (mass p) (fun x => (mass_pos p x).le) (fun _ => ())
    (tau p m) (fun _ => n + 1) hcard
  have hc : cell (mass p) (fun _ => ()) () = 1 := by simp [cell, mass_sum]
  simp only [hc, Nat.cast_add, Nat.cast_one, one_div, Real.log_inv, ← sum_mul, mass_sum,
    one_mul] at h
  exact neg_le.mp h

/-- The survival penalty is exactly time entropy minus the mean self-information
of the strict record event. All three quantities are conditional on the same mask. -/
theorem survival_entropy_identity :
    expect p (fun x => peak p m x + Real.log (survival p m (tau p m x))) =
      expect p (peak p m) - timeEntropy p m -
        expect p (fun x => Real.log (prob p (Record p m (tau p m x)))) := by
  rw [timeEntropy, sub_neg_eq_add]
  simp only [expect, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hr : 0 < prob p (Record p m (tau p m x)) := by
    have h := realized_pos p (tau p m) x
    rw [time_factorization] at h
    exact (mul_pos_iff_of_pos_right (survival_pos p m x)).mp h
  rw [time_factorization, Real.log_mul hr.ne' (survival_pos p m x).ne']
  ring

theorem mask_entropy_converse {f : Bits n → Bits n} (hf : Causal f) :
    expect p (peak p m) - timeEntropy p m ≤ divergence p m f := by
  refine le_trans ?_ (shared_mask_converse p m hf)
  rw [timeEntropy, sub_neg_eq_add, expect, expect, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mass_pos p x).le
  apply Real.log_le_log (realized_pos p (tau p m) x)
  rw [time_factorization]
  exact mul_le_of_le_one_left (survival_pos p m x).le (prob_le_one p _)

/-- For any independent mask law, the entropy cost after averaging is `H(τ | M)`,
not the entropy of the unconditional maximizing time. Normalization of the mask
weights is unnecessary. The tree may even depend on the fixed mask. -/
theorem averaged_mask_converse (μ : Mask n → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (f : Mask n → Bits n → Bits n) (hf : ∀ a, Causal (f a)) :
    (∑ a, μ a * expect p (peak p a)) - (∑ a, μ a * timeEntropy p a) ≤
      ∑ a, μ a * divergence p a (f a) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (mask_entropy_converse p a (hf a)) (hμ a)

end
end CriticalOverlap
