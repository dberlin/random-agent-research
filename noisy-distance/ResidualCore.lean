module

public import Block
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Noise.Residual
noncomputable section
open Finset
open scoped Classical

variable {X : Type} {H : Family X} {n m u l : ℕ}

/-- An atom stores a point and the old label. When the label changes,
its contribution to old loss minus new loss is either +1 or -1. -/
abbrev Atom (X : Type) := Option (X × Bool)

def value (h : X → Bool) : Atom X → ℝ
  | none => 0
  | some (x, b) => if b = h x then -1 else 1

theorem value_bound (h : X → Bool) (z : Atom X) : |value h z| ≤ 1 := by
  rcases z with _ | ⟨x, b⟩
  · simp [value]
  · by_cases hb : b = h x <;> simp [value, hb]

abbrev Score (X : Type) := (X → Bool) → ℝ

def sample (W : ℕ) (z : Fin m → Atom X) (h : X → Bool) : ℝ :=
  (W : ℝ) * ((∑ j, value h (z j)) / m)

/-- A finite positive mixture representing a signed correction, before rounding.
The index type and weights are not carried in the state. -/
def Mixture (W : ℕ) (Y : Score X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (z : I → Atom X),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = W ∧ ∀ h, (∑ i, w i * value h (z i)) = Y h

theorem Mixture.add {W V : ℕ} {Y Z : Score X} (a : Mixture W Y) (b : Mixture V Z) :
    Mixture (W + V) (fun h => Y h + Z h) := by
  obtain ⟨I, iI, w, z, hw, hW, hY⟩ := a
  obtain ⟨J, iJ, v, t, hv, hV, hZ⟩ := b
  refine ⟨I ⊕ J, inferInstance, Sum.elim w v, Sum.elim z t, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hw i
    · exact hv j
  · simp [Fintype.sum_sum_type, hW, hV]
  · intro h
    simp [Fintype.sum_sum_type, hY, hZ]

theorem sample_mixture (hm : 0 < m) (W : ℕ) (z : Fin m → Atom X) :
    Mixture W (sample W z) := by
  refine ⟨Fin m, inferInstance, fun _ => (W : ℝ) / m, z, fun _ => by positivity, ?_, ?_⟩
  · have h : (m : ℝ) ≠ 0 := by positivity
    simp [nsmul_eq_mul, mul_div_cancel₀ _ h]
  · intro h
    rw [← mul_sum, sample, div_mul_eq_mul_div, mul_div_assoc]

private theorem loss_sum (A : Finset X) (f h : X → Bool) :
    (dist A f h : ℝ) = ∑ x ∈ A, if f x ≠ h x then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp [dist]

theorem rebase (A : Finset X) (a b : X → Bool) :
    Mixture (dist A a b) (fun h => (dist A a h : ℝ) - dist A b h) := by
  let D := A.filter fun x => a x ≠ b x
  refine ⟨↥D, inferInstance, fun _ => 1, fun x => some (x, a x), fun _ => zero_le_one, ?_, ?_⟩
  · simp [D, dist]
  · intro h
    simp only [one_mul]
    rw [sum_coe_sort D (fun x => value h (some (x, a x))), loss_sum, loss_sum, ← sum_sub_distrib]
    unfold D
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    cases a x <;> cases b x <;> cases hh : h x <;> simp [value, hh]

/-- The only approximation primitive required by deterministic merges. -/
def Compresses (H : Family X) (u m : ℕ) : Prop :=
  ∀ (W : ℕ) (Y : Score X), Mixture W Y → ∃ z : Fin m → Atom X,
    ∀ h ∈ H, (u : ℝ) * |sample W z h - Y h| ≤ W

/-- Only the baseline, an integer mass and the signed sample travel upwards. -/
abbrev Summary (H : Family X) (n m : ℕ) :=
  ↥H × Fin (2 ^ (2 * n + 4)) × (Fin m → Atom X)

def estimate (A : Finset X) (s : Summary H n m) (h : X → Bool) : ℝ :=
  (dist A s.1.val h : ℝ) + sample s.2.1.val s.2.2 h

def allowance (n i : ℕ) := 4 * (n + 1) * i

/-- Quantifying over every comparator avoids choosing a true minimizer.
All errors are multiplied by the common positive precision parameter `u`. -/
def Accurate (H : Family X) (u n i : ℕ) (A : Finset X) (f : X → Bool) (Y : Score X) :=
  ∀ t ∈ H, ∀ h ∈ H, (u : ℝ) * |Y h - dist A f h| ≤ (allowance n i : ℝ) * dist A f t

structure Good (H : Family X) (u n m l : ℕ) (A : Finset X) (f : X → Bool)
    (s : Summary H n m) : Prop where
  baseline : ∀ t ∈ H, dist A f s.1.val ≤ 2 * dist A f t
  mass : ∀ t ∈ H, s.2.1.val ≤ 4 * (l + 1) * dist A f t
  accurate : Accurate H u n (l + 1) A f (estimate A s)

private theorem union_dist {A B : Finset X} (hd : Disjoint A B) (a b : X → Bool) :
    dist (A ∪ B) a b = dist A a b + dist B a b := by
  unfold dist
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

private theorem triangle (A : Finset X) (a b f : X → Bool) :
    dist A a b ≤ dist A f a + dist A f b := by
  apply le_trans _ (card_union_le (A.filter fun x => f x ≠ a x) (A.filter fun x => f x ≠ b x))
  apply card_le_card
  intro x hx
  obtain ⟨ha, hn⟩ := mem_filter.mp hx
  by_cases h : f x = a x
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha, h.symm ▸ hn⟩))
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha, h⟩))

private theorem err_add {a b c d e i j : ℝ} (hu : 0 ≤ e)
    (ha : e * |a - b| ≤ i) (hc : e * |c - d| ≤ j) :
    e * |(a + c) - (b + d)| ≤ i + j := by
  rw [add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hu).trans
    (by rw [mul_add]; exact add_le_add ha hc)

private theorem optimizer {A : Finset X} {f : X → Bool} {Y : Score X} (hu : 0 < u)
    (he : 2 * allowance n l ≤ u) (ha : Accurate H u n l A f Y)
    {b : X → Bool} (hb : b ∈ H) (hmin : ∀ t ∈ H, Y b ≤ Y t) (t : X → Bool) (ht : t ∈ H) :
    dist A f b ≤ 2 * dist A f t := by
  have hU : (0 : ℝ) < u := by exact_mod_cast hu
  have hE : (2 : ℝ) * allowance n l ≤ u := by exact_mod_cast he
  have hT : (0 : ℝ) ≤ dist A f t := by positivity
  suffices (dist A f b : ℝ) ≤ 2 * dist A f t by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hU
  linarith only [ha t ht b hb, ha t ht t ht, mul_le_mul_of_nonneg_right hE hT,
    mul_le_mul_of_nonneg_left (hmin t ht) hU.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (Y b - dist A f b)) hU.le,
    mul_le_mul_of_nonneg_left (le_abs_self (Y t - dist A f t)) hU.le]

private theorem rounded {a b c d e w : ℝ} (hu : 0 ≤ e) (hd : 0 ≤ d)
    (hl : l ≤ n) (ha : e * |a - b| ≤ w) (hb : e * |b - c| ≤ (allowance n l : ℝ) * d)
    (hw : w ≤ ((4 * (l + 1) : ℕ) : ℝ) * d) :
    e * |a - c| ≤ (allowance n (l + 1) : ℝ) * d := by
  have hle : 4 * (l + 1) + allowance n l ≤ allowance n (l + 1) := by
    unfold allowance
    rw [mul_add (4 * (n + 1)) l 1, mul_one, add_comm]
    exact Nat.add_le_add_left (by omega) _
  have hr : ((4 * (l + 1) : ℕ) : ℝ) + allowance n l ≤ allowance n (l + 1) := by
    exact_mod_cast hle
  calc
    _ ≤ e * (|a - b| + |b - c|) := mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hu
    _ ≤ _ := by
      rw [mul_add]
      exact (add_le_add (ha.trans hw) hb).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hr hd)

private theorem mass_fits [Fintype X] {A : Finset X} {f t : X → Bool} (hl : l ≤ n)
    (hx : Fintype.card X ≤ 2 ^ n) : 4 * (l + 1) * dist A f t < 2 ^ (2 * n + 4) := by
  have hl' : l + 1 ≤ 2 ^ n := by have := Nat.lt_two_pow_self (n := n); omega
  have hd : dist A f t ≤ 2 ^ n := (card_le_univ _).trans hx
  calc
    _ ≤ 4 * (2 ^ n) * 2 ^ n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hl') hd
    _ = 2 ^ (2 * n + 2) := by rw [two_mul, pow_add, pow_add]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

/-- The optimizer and compression are chosen before quantification over the
unknown labels. A mass too large to encode implies no compatible labeling. -/
private theorem encode [Fintype X] (hH : H.Nonempty) (hx : Fintype.card X ≤ 2 ^ n)
    (hu : 0 < u) (hl : l ≤ n) (he : 2 * allowance n l ≤ u) (hc : Compresses H u m)
    (A : Finset X) (Y : Score X) (W : (X → Bool) → ℕ)
    (hmix : ∀ b, Mixture (W b) (fun h => Y h - dist A b h)) :
    ∃ s : Summary H n m, ∀ f, Accurate H u n l A f Y →
      (∀ t ∈ H, ∀ b ∈ H, dist A f b ≤ 2 * dist A f t → W b ≤ 4 * (l + 1) * dist A f t) →
      Good H u n m l A f s := by
  obtain ⟨b, hb, hmin⟩ := exists_min_image H Y hH
  obtain ⟨z, hz⟩ := hc _ _ (hmix b)
  let cap := 2 ^ (2 * n + 4)
  refine ⟨(⟨b, hb⟩, ⟨W b % cap, Nat.mod_lt _ (by unfold cap; positivity)⟩, z), ?_⟩
  intro f ha hw
  have hb' := optimizer hu he ha hb hmin
  have hm : ∀ t ∈ H, W b ≤ 4 * (l + 1) * dist A f t :=
    fun t ht => hw t ht b hb (hb' t ht)
  have hfit : W b % cap = W b := Nat.mod_eq_of_lt ((hm b hb).trans_lt (mass_fits hl hx))
  refine ⟨hb', ?_, ?_⟩
  · change ∀ t ∈ H, W b % cap ≤ _
    rw [hfit]
    exact hm
  · intro t ht h hh
    change (u : ℝ) * |(dist A b h : ℝ) + sample (W b % cap) z h - dist A f h| ≤ _
    rw [hfit]
    refine rounded (w := W b) (by positivity) (by positivity) hl ?_ (ha t ht h hh) ?_
    · have hstep := hz h hh
      rw [show (dist A b h : ℝ) + sample (W b) z h - Y h =
        sample (W b) z h - (Y h - dist A b h) by ring]
      exact hstep
    · exact_mod_cast hm t ht

theorem leaf_exists [Fintype X] (hH : H.Nonempty) (hx : Fintype.card X ≤ 2 ^ n)
    (hu : 0 < u) (hc : Compresses H u m) (x : X) (y : Bool) :
    ∃ s : Summary H n m, ∀ f, f x = y → Good H u n m 0 {x} f s := by
  let a : X → Bool := fun _ => y
  obtain ⟨s, hs⟩ := encode hH hx hu (Nat.zero_le n) (by simp [allowance]) hc {x}
    (fun h => dist {x} a h) (fun b => dist {x} a b) (rebase {x} a)
  refine ⟨s, ?_⟩
  intro f hf
  have hEq (h : X → Bool) : dist {x} a h = dist {x} f h := by
    unfold dist
    congr 1
    apply filter_congr
    intro w hw
    rw [mem_singleton.mp hw, hf]
  apply hs
  · intro t ht h hh
    simp [hEq, allowance]
  · intro t ht b hb hd
    rw [hEq]
    omega

private theorem reroot (hm : 0 < m) (A : Finset X) (s : Summary H n m) (b : X → Bool) :
    Mixture (dist A s.1.val b + s.2.1.val) (fun h => estimate A s h - dist A b h) := by
  simpa only [estimate, sub_add_eq_add_sub] using
    (rebase A s.1.val b).add (sample_mixture hm s.2.1.val s.2.2)

theorem merge_exists [Fintype X] (hH : H.Nonempty) (hx : Fintype.card X ≤ 2 ^ n)
    (hu : 0 < u) (hm : 0 < m) (he : 2 * allowance n (n + 1) ≤ u) (hc : Compresses H u m)
    (l : ℕ) (A B : Finset X) (s t : Summary H n m) :
    ∃ v : Summary H n m, ∀ f, l < n → Disjoint A B →
      Good H u n m l A f s → Good H u n m l B f t → Good H u n m (l + 1) (A ∪ B) f v := by
  by_cases h : l < n ∧ Disjoint A B
  case neg => exact ⟨s, fun _ hl hd => (h ⟨hl, hd⟩).elim⟩
  obtain ⟨hl, hd⟩ := h
  let Y := fun a => estimate A s a + estimate B t a
  let W := fun b => dist A s.1.val b + s.2.1.val + (dist B t.1.val b + t.2.1.val)
  have hmix (b : X → Bool) : Mixture (W b) (fun a => Y a - dist (A ∪ B) b a) := by
    simp only [Y, union_dist hd, Nat.cast_add, add_sub_add_comm]
    exact (reroot hm A s b).add (reroot hm B t b)
  have he' : 2 * allowance n (l + 1) ≤ u :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl.le))).trans he
  obtain ⟨v, hv⟩ := encode hH hx hu hl he' hc (A ∪ B) Y W hmix
  refine ⟨v, ?_⟩
  intro f _ _ hs ht
  apply hv
  · intro a ha b hb
    rw [union_dist hd, union_dist hd, Nat.cast_add, Nat.cast_add, mul_add]
    exact err_add (by positivity) (hs.accurate a ha b hb) (ht.accurate a ha b hb)
  · intro a ha b hb hba
    rw [union_dist hd, union_dist hd] at hba
    rw [union_dist hd]
    unfold W
    linarith only [triangle A s.1.val b f, triangle B t.1.val b f, hba,
      hs.mass a ha, ht.mass a ha, hs.baseline a ha, ht.baseline a ha]

theorem card_summary [Fintype X] {p : ℕ} (hp : H.card ≤ 2 ^ p) (hx : Fintype.card X ≤ 2 ^ n) :
    Fintype.card (Summary H n m) ≤ 2 ^ (p + (2 * n + 4) + (n + 2) * m) := by
  have hAtom : Fintype.card (Atom X) ≤ 2 ^ (n + 2) := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, pow_add]
    have h : 0 < 2 ^ n := by positivity
    omega
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, pow_add 2 (p + (2 * n + 4)), pow_add 2 p,
    pow_mul 2 (n + 2), mul_assoc]
  exact Nat.mul_le_mul hp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAtom m))

variable [Fintype X] {K g p b : ℕ}

private def report (u K : ℕ) (s : Summary H n m) : Bool :=
  decide (∃ h ∈ H, (u : ℝ) * estimate univ s h ≤ ((u : ℝ) + allowance n (n + 1)) * K)

private theorem finish (he : 2 * allowance n (n + 1) ≤ u)
    (hgap : allowance n (n + 1) * (2 * K + g) < u * g)
    (f : X → Bool) (s : Summary H n m) (hs : Good H u n m n univ f s) :
    (Near H K f → report u K s = true) ∧ (Far H (K + g) f → report u K s = false) := by
  have hu : (0 : ℝ) ≤ u := by positivity
  constructor
  · rintro ⟨h, hh, hl⟩
    apply decide_eq_true
    refine ⟨h, hh, ?_⟩
    have hd : (dist univ f h : ℝ) ≤ K := by exact_mod_cast hl
    have hmax := mul_le_mul_of_nonneg_left hd
      (show (0 : ℝ) ≤ u + (allowance n (n + 1) : ℝ) by positivity)
    linarith only [hs.accurate h hh h hh, hmax,
      mul_le_mul_of_nonneg_left (le_abs_self (estimate univ s h - dist univ f h)) hu]
  · intro hf
    apply decide_eq_false
    rintro ⟨h, hh, hle⟩
    have hd : (K : ℝ) + g ≤ dist univ f h := by exact_mod_cast hf h hh
    have hsep : (allowance n (n + 1) : ℝ) * (2 * K + g) < (u : ℝ) * g := by
      exact_mod_cast hgap
    have hpos : (0 : ℝ) ≤ (u : ℝ) - allowance n (n + 1) := by
      apply sub_nonneg.mpr
      exact_mod_cast (show allowance n (n + 1) ≤ u by omega)
    linarith only [hs.accurate h hh h hh, hle, hsep, mul_le_mul_of_nonneg_left hd hpos,
      mul_le_mul_of_nonneg_left (neg_le_abs (estimate univ s h - dist univ f h)) hu]

theorem assemble (hH : H.Nonempty) (hp : H.card ≤ 2 ^ p) (hx : Fintype.card X ≤ 2 ^ n)
    (hu : 0 < u) (hm : 0 < m) (he : 2 * allowance n (n + 1) ≤ u)
    (hgap : allowance n (n + 1) * (2 * K + g) < u * g)
    (hc : Compresses H u m) (hbits : p + (2 * n + 4) + (n + 2) * m ≤ b) :
    Nonempty (Block H n K g b) := by
  let start := leaf_exists hH hx hu hc
  let join := merge_exists hH hx hu hm he hc
  exact ⟨{
    State := Summary H n m
    finite := inferInstance
    bound := (card_summary hp hx).trans (Nat.pow_le_pow_right (by decide) hbits)
    good := Good H u n m
    leaf := fun x y => (start x y).choose
    merge := fun l A B s t => (join l A B s t).choose
    report := report u K
    init := fun x f => (start x (f x)).choose_spec f rfl
    combine := fun l A B f s t => (join l A B s t).choose_spec f
    finish := finish he hgap
  }⟩

end
end Noise.Residual
