module
public import CycleTensor
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section
namespace CHSH
noncomputable section
open Finset

namespace Sphere

variable {n k ℓ : ℕ}

private def diff (c x : Word n) : Finset (Fin n) := univ.filter fun i => x i ≠ c i

private def flipAt (c : Word n) (s : Finset (Fin n)) : Word n :=
  fun i => if i ∈ s then !(c i) else c i

private lemma diff_flipAt (c : Word n) (s : Finset (Fin n)) : diff c (flipAt c s) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [diff, flipAt, hi]

private lemma flipAt_diff (c x : Word n) : flipAt c (diff c x) = x := by
  funext i
  cases h : x i <;> cases g : c i <;> simp [flipAt, diff, h, g]

private def shell (k : ℕ) (c : Word n) := univ.filter fun x => (diff c x).card = k

private lemma mem_shell (c x : Word n) : x ∈ shell k c ↔ (diff c x).card = k := by
  simp [shell]

private lemma shell_comm (c x : Word n) : c ∈ shell k x ↔ x ∈ shell k c := by
  have he : diff x c = diff c x := by
    ext i
    simp [diff, ne_comm]
  rw [mem_shell, mem_shell, he]

private lemma card_shell (k : ℕ) (c : Word n) : (shell k c).card = n.choose k := by
  calc
    _ = (powersetCard k (univ : Finset (Fin n))).card := by
      refine card_bij (fun x _ => diff c x) (fun x hx =>
        mem_powersetCard.mpr ⟨subset_univ _, (mem_shell c x).mp hx⟩) ?_ ?_
      · intro x _ y _ h
        simpa only [flipAt_diff] using congrArg (flipAt c) h
      · intro s hs
        refine ⟨flipAt c s, (mem_shell _ _).mpr ?_, diff_flipAt c s⟩
        rw [diff_flipAt, (mem_powersetCard.mp hs).2]
    _ = _ := by simp

private def alice (p : Word n → Word n) (x : Word n) : Word n := fun i => x i && p x i
private def bob (p : Word n → Word n) (y : Word n) : Word n := fun i => !(y i) && p y i

private lemma shared_losses (c x y : Word n) :
    losses x y (alice (fun _ => c) x) (bob (fun _ => c) y) = (diff c x ∩ diff c y).card := by
  have h : diff c x ∩ diff c y = univ.filter (fun i => x i ≠ c i ∧ y i ≠ c i) := by
    ext i
    simp [diff]
  rw [← Nat.cast_id (diff c x ∩ diff c y).card, h, ← sum_boole]
  unfold losses
  refine sum_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> cases hc : c i <;> simp [alice, bob, hx, hy, hc]

/-- For a fixed first error set, choose an overlap and the remaining errors independently. -/
private lemma count_overlap (hl : ℓ ≤ k) (c x : Word n) (hx : x ∈ shell k c) :
    k.choose ℓ * (n-k).choose (k-ℓ) ≤
      ((shell k c).filter fun y => (diff c x ∩ diff c y).card = ℓ).card := by
  let s := diff c x
  have hs : s.card = k := (mem_shell _ _).mp hx
  let pairs := (powersetCard ℓ s) ×ˢ (powersetCard (k-ℓ) sᶜ)
  have split (a : Finset (Fin n) × Finset (Fin n)) (ha : a ∈ pairs) :
      (a.1 ∪ a.2).card = k ∧ s ∩ (a.1 ∪ a.2) = a.1 ∧ sᶜ ∩ (a.1 ∪ a.2) = a.2 := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp ha
    obtain ⟨h₁, r₁⟩ := mem_powersetCard.mp h₁
    obtain ⟨h₂, r₂⟩ := mem_powersetCard.mp h₂
    have hd : Disjoint a.1 a.2 := disjoint_left.mpr fun _ hi hj => mem_compl.mp (h₂ hj) (h₁ hi)
    refine ⟨by rw [card_union_of_disjoint hd, r₁, r₂, Nat.add_sub_of_le hl], ?_, ?_⟩
    · ext i
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨hi,h⟩ => h.resolve_right (fun h' => mem_compl.mp (h₂ h') hi),
        fun hi => ⟨h₁ hi, .inl hi⟩⟩
    · ext i
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨hi,h⟩ => h.resolve_left (fun h' => mem_compl.mp hi (h₁ h')),
        fun hi => ⟨h₂ hi, .inr hi⟩⟩
  have hp : pairs.card = k.choose ℓ * (n-k).choose (k-ℓ) := by
    simp [pairs, card_compl, hs]
  rw [← hp]
  refine card_le_card_of_injOn (fun a => flipAt c (a.1 ∪ a.2)) ?_ ?_
  · intro a ha
    obtain ⟨h, h', _⟩ := split a ha
    apply mem_filter.mpr
    rw [mem_shell, diff_flipAt, h, h']
    exact ⟨rfl, (mem_powersetCard.mp (mem_product.mp ha).1).2⟩
  · intro a ha b hb e
    have h := congrArg (diff c) e
    simp only [diff_flipAt] at h
    apply Prod.ext
    · rw [← (split a ha).2.1, ← (split b hb).2.1, h]
    · rw [← (split a ha).2.2, ← (split b hb).2.2, h]

/-- The shared ranking is chosen before either question is seen. -/
private def Ordered (k : ℕ) (p : Word n → Word n) : Prop :=
  ∃ r : Word n → ℕ, Function.Injective r ∧
    ∀ x, p x ∈ shell k x ∧ ∀ c ∈ shell k x, r (p x) ≤ r c

private lemma ordered_exists (hk : k ≤ n) : ∃ p : Word n → Word n, Ordered k p := by
  let r := fun x : Word n => (Fintype.equivFin _ x).val
  have h (x : Word n) := exists_min_image (shell k x) r
    (card_pos.mp (by rw [card_shell]; exact Nat.choose_pos hk))
  choose p hp using h
  exact ⟨p, r, Fin.val_injective.comp (Fintype.equivFin _).injective, hp⟩

private def promote (k : ℕ) (p : Word n → Word n) (c x : Word n) : Word n :=
  if x ∈ shell k c then c else p x

private lemma ordered_promote {p : Word n → Word n} (hp : Ordered k p) (c : Word n) :
    Ordered k (promote k p c) := by
  obtain ⟨r, hr, h⟩ := hp
  refine ⟨fun d => if d = c then 0 else r d + 1, ?_, ?_⟩
  · intro d e he
    by_cases hd : d = c <;> by_cases he' : e = c <;> simp [hd, he', hr.eq_iff] at he ⊢
    exact he
  · intro x
    unfold promote
    by_cases hx : x ∈ shell k c
    · rw [ite_eq_left hx]
      exact ⟨(shell_comm _ _).mpr hx, fun _ _ => by simp⟩
    · rw [ite_eq_right hx]
      refine ⟨(h x).1, fun d hd => ?_⟩
      have ne (z : Word n) (hz : z ∈ shell k x) : z ≠ c := by
        rintro rfl
        exact hx ((shell_comm _ _).mp hz)
      simp only [ne _ (h x).1, ne d hd, ↓reduceIte]
      exact Nat.add_le_add_right ((h x).2 d hd) _

private def hit (ℓ : ℕ) (p : Word n → Word n) (x y : Word n) : ℕ :=
  if losses x y (alice p x) (bob p y) = ℓ then 1 else 0

private def inside (k ℓ : ℕ) (c x y : Word n) : ℕ :=
  if x ∈ shell k c then (if y ∈ shell k c then hit ℓ (fun _ => c) x y else 0) else 0

private lemma count_inside (hl : ℓ ≤ k) (c : Word n) :
    n.choose k * (k.choose ℓ * (n-k).choose (k-ℓ)) ≤ ∑ x, ∑ y, inside k ℓ c x y := by
  calc
    _ = ∑ _x ∈ shell k c, k.choose ℓ * (n-k).choose (k-ℓ) := by simp [card_shell]
    _ ≤ ∑ x ∈ shell k c, ∑ y ∈ shell k c, hit ℓ (fun _ => c) x y := by
      refine sum_le_sum fun x hx => ?_
      simp only [hit, shared_losses, sum_boole, Nat.cast_id]
      exact count_overlap hl c x hx
    _ = _ := by simp [shell, sum_filter, inside, sum_ite_irrel]

private def charge (k ℓ : ℕ) (p : Word n → Word n) (c x y : Word n) : ℕ :=
  ((if x ∈ shell k c then 1 else 0) + (if y ∈ shell k c then 1 else 0)) * hit ℓ p x y

/-- Moving a center to the front only disrupts pairs with an endpoint on its sphere. -/
private lemma move_front (k ℓ : ℕ) (p : Word n → Word n) (c x y : Word n) :
    hit ℓ p x y + inside k ℓ c x y ≤ hit ℓ (promote k p c) x y + charge k ℓ p c x y := by
  unfold inside charge hit alice bob promote
  by_cases hx : x ∈ shell k c <;> by_cases hy : y ∈ shell k c <;>
    simp only [hx, hy, ↓reduceIte] <;> omega

private lemma sum_charge (k ℓ : ℕ) (p : Word n → Word n) (x y : Word n) :
    ∑ c, charge k ℓ p c x y = 2 * n.choose k * hit ℓ p x y := by
  have count (w : Word n) : (∑ c : Word n, if w ∈ shell k c then 1 else 0 : ℕ) = n.choose k := by
    simp only [shell_comm w, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, card_shell]
  unfold charge
  rw [← sum_mul, sum_add_distrib, count, count, two_mul]

/-- Maximize over deterministic shared orders. Summing the move-to-front inequalities
replaces the random-order averaging argument; each endpoint is charged exactly `n.choose k` times. -/
private lemma best_order (hk : k ≤ n) (hl : ℓ ≤ k) :
    ∃ p : Word n → Word n, 2^n * (k.choose ℓ * (n-k).choose (k-ℓ)) ≤
      2 * ∑ x, ∑ y, hit ℓ p x y := by
  classical
  let orders := univ.filter (Ordered (n := n) k)
  obtain ⟨p₀,h₀⟩ := ordered_exists hk
  obtain ⟨p,hp,hmax⟩ := exists_max_image orders (fun p => ∑ x, ∑ y, hit ℓ p x y)
    ⟨p₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  have per (c : Word n) : n.choose k * (k.choose ℓ * (n-k).choose (k-ℓ)) ≤
      ∑ x, ∑ y, charge k ℓ p c x y := by
    have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
      move_front k ℓ p c x y
    simp only [sum_add_distrib] at h
    have hm := hmax (promote k p c)
      (mem_filter.mpr ⟨mem_univ _, ordered_promote (mem_filter.mp hp).2 c⟩)
    exact (count_inside hl c).trans (Nat.le_of_add_le_add_left
      (h.trans (Nat.add_le_add_right hm _)))
  refine ⟨p, Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hk)⟩
  calc
    _ = ∑ _c : Word n, n.choose k * (k.choose ℓ * (n-k).choose (k-ℓ)) := by
      simp [Word, mul_left_comm]
    _ ≤ ∑ c, ∑ x, ∑ y, charge k ℓ p c x y := sum_le_sum fun c _ => per c
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_comm (γ := Word n) (α := Word n) (f := fun c y => charge k ℓ p c _ y)]
      simp only [sum_charge, ← mul_sum]
      ring

end Sphere
open Sphere

/-- A deterministic strategy grounded on both sides achieves the finite sphere bound
for independent uniform words. If `k - ℓ > n - k`, the second binomial is zero. -/
theorem sphere_lower_bound {n k ℓ : ℕ} (hk : k ≤ n) (hl : ℓ ≤ k) :
    ∃ f g : Word n → Word n,
      (∀ x i, x i = false → f x i = false) ∧ (∀ y i, y i = true → g y i = false) ∧
      (k.choose ℓ : ℝ) * (n-k).choose (k-ℓ) / 2^(n+1) ≤
        (∑ x, ∑ y, if losses x y (f x) (g y) = ℓ then (1 : ℝ) else 0) / 4^n := by
  obtain ⟨p,hp⟩ := best_order hk hl
  refine ⟨alice p, bob p, fun x i h => by simp [alice, h], fun y i h => by simp [bob, h], ?_⟩
  have h : (2 : ℝ)^n * ((k.choose ℓ : ℝ) * (n-k).choose (k-ℓ)) ≤
      2 * ∑ x, ∑ y, (hit ℓ p x y : ℝ) := by exact_mod_cast hp
  simp only [hit, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ, show (4 : ℝ) = 2 * 2 by norm_num,
    mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2^n by positivity)]

end
end CHSH
