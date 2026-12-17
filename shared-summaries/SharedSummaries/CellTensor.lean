module
public import SharedSummaries.CellDigit
public import SharedSummaries.CellEnergy

/-! Tensor the digit identities, appending ternary digits from low to high.
We translate each signed mask by one stride, harmless inside the absolute value. -/
@[expose] public section
namespace SharedSummaries.Cell
open Finset
noncomputable section

variable {b : ℕ} {V : Type} [Fintype V]

def mass (b : ℕ) (f : Word (2*b) → ℝ) (q : V → ℕ) (w : V → ℝ) : ℝ :=
  ∑ p ∈ primes b, ∑ j ∈ Ico 1 p, ‖trig f ((j:ℝ)/p)‖ * ‖poly phase q w ((j:ℝ)/p)‖

structure Ready (S : Finset (Fin b)) (q : V → ℕ) (w : V → ℝ) (T : ℝ) : Prop where
  inj : Function.Injective q
  bound : ∀ i, q i < 4^b
  below : ∀ a ∈ S, ∀ i, q i < 4^a.val
  nonneg : 0 ≤ T
  square : ∑ i, w i ^ 2 = T^2
  total : (∑ i, |w i|)^2 * 2^S.card ≤ 2^b * T^2

def append (q : V → ℕ) (a : Fin b) (i : V × Fin 3) := q i.1 + i.2.val * 4^a.val

def times (w : V → ℝ) (u : Fin 3 → ℝ) (i : V × Fin 3) := w i.1 * u i.2

private theorem extend {S : Finset (Fin b)} {a : Fin b} (ha : ∀ j ∈ S, a < j)
    {q : V → ℕ} {w : V → ℝ} {T : ℝ} (h : Ready (insert a S) q w T)
    (u : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hs : ∑ j, u j ^ 2 = r^2)
    (ht : (∑ j, |u j|)^2 = 2*r^2) : Ready S (append q a) (times w u) (T*r) := by
  have hlo := h.below a (mem_insert_self _ _)
  have limit (i : V × Fin 3) (m : ℕ) (hm : a.val < m) : append q a i < 4^m := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 4) hm)
    rw [pow_succ]
    unfold append
    have := Nat.mul_le_mul_right (4^a.val) (show i.2.val ≤ 2 by omega)
    have := hlo i.1
    omega
  refine ⟨?_, fun i => limit i b a.isLt, fun j hj i => limit i j.val (ha j hj),
    mul_nonneg h.nonneg hr, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    change q i + j.val * 4^a.val = q k + l.val * 4^a.val at e
    have eq := congrArg (· % 4^a.val) e
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlo i), Nat.mod_eq_of_lt (hlo k)] at eq
    obtain rfl := h.inj eq
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 4^a.val)
      (Nat.add_left_cancel e)))
  · simp only [Fintype.sum_prod_type, times, mul_pow, ← mul_sum, hs, ← sum_mul, h.square]
  · have hn : a ∉ S := fun h => lt_irrefl a (ha a h)
    have H := h.total
    rw [card_insert_of_notMem hn, pow_succ] at H
    simp only [Fintype.sum_prod_type, times, abs_mul, ← mul_sum, ← sum_mul, mul_pow, ht]
    convert mul_le_mul_of_nonneg_right H (sq_nonneg r) using 1 <;> ring

private theorem factor (q : V → ℕ) (w : V → ℝ) (a : Fin b) (u : Fin 3 → ℝ) (t : ℝ) :
    poly phase (append q a) (times w u) t =
      poly phase q w t * mask u (phase ((2:ℝ)^(evenPos a).val * t)) := by
  have e : (2:ℝ)^(evenPos a).val = 4^a.val := by
    change (2:ℝ)^(2*a.val) = _
    rw [pow_mul]; norm_num
  rw [e]
  rw [poly, Fintype.sum_prod_type, poly, mask, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [times, append]
  push_cast
  rw [add_mul, phase_add, mul_assoc (j.val:ℝ), phase_mul j.val]
  ring

private theorem triangle (f : Word (2*b) → ℝ) (a : Fin b) (q : V → ℕ) (w : V → ℝ)
    (hf : ∀ x y, (∀ j, j ≠ evenPos a → x j = y j) → f x = f y) :
    mass b f q w ≤ mass b f (append q a) (times w plus) +
      mass b (twist (evenPos a) f) (append q a) (times w minus) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [factor, factor, ← norm_mul, ← norm_mul, ← norm_mul]
  let t := (j:ℝ)/p
  let z := phase ((2:ℝ)^(evenPos a).val * t)
  have e : trig f t * z = _ := split_digit f (evenPos a) hf t
  have hz : ‖z‖ = 1 := norm_phase _
  rw [← mul_one ‖trig f t * poly phase q w t‖, ← hz, ← norm_mul]
  apply le_trans _ (norm_add_le _ _)
  apply le_of_eq
  congr 1
  rw [mul_right_comm (trig f t), e, add_mul]
  ring

/-- A square-sum estimate at the leaves suffices to gain `γ` at each free digit. -/
theorem tensor (K : ℝ)
    (base : ∀ {U : Type} [Fintype U] (f : Word (2*b) → ℝ) (q : U → ℕ) (w : U → ℝ) (T : ℝ),
      (∀ x, |f x| ≤ 1) → Ready (∅ : Finset (Fin b)) q w T → mass b f q w ≤ K*T)
    (S : Finset (Fin b)) (f : Word (2*b) → ℝ) (q : V → ℕ) (w : V → ℝ) (T : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (h : Ready S q w T)
    (free : ∀ x y, (∀ i, i ∉ S.image evenPos → x i = y i) → f x = f y) :
    mass b f q w ≤ K*T*γ^S.card := by
  induction S using Finset.induction_on_min generalizing V f T with
  | empty => simpa using base f q w T hf h
  | insert a S ha ih =>
    have hn : a ∉ S := fun he => lt_irrefl a (ha a he)
    have hi : evenPos a ∉ S.image evenPos := by
      rintro he
      obtain ⟨j,hj,e⟩ := mem_image.mp he
      have := congrArg Fin.val e
      simp only [evenPos] at this
      exact hn ((show j = a from Fin.ext (by omega)) ▸ hj)
    have rest : ∀ x y, (∀ i, i ∉ S.image evenPos → x i = y i) → f x = f y := by
      intro x y he
      apply free x y
      intro i hne
      exact he i (fun hm => hne (by rw [image_insert]; exact mem_insert_of_mem hm))
    refine (triangle f a q w (fun x y e => free x y (fun i hi => e i (by
      rintro rfl; exact hi (mem_image_of_mem _ (mem_insert_self _ _)))))).trans ?_
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hp := extend ha h plus (Real.sqrt 2/2) (by positivity)
      (by norm_num [Fin.sum_univ_three, plus, div_pow, sq])
      (by norm_num [Fin.sum_univ_three, plus, div_pow, sq])
    have hm := extend ha h minus (Real.sqrt 2/6) (by positivity)
      (by norm_num [Fin.sum_univ_three, minus, div_pow, sq])
      (by norm_num [Fin.sum_univ_three, minus, div_pow, sq])
    refine (add_le_add (ih f _ _ _ hf hp rest) (ih (twist (evenPos a) f) _ _ _ ?_ hm ?_)).trans ?_
    · intro x; simpa [twist, abs_mul, abs_sign] using hf x
    · intro x y e; unfold twist; rw [rest x y e, e _ hi]
    · rw [card_insert_of_notMem hn, pow_succ, γ]; exact le_of_eq (by ring)

end
end SharedSummaries.Cell
