module

public import BandVolume
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band.Lattice
open Finset

/-- Positive, one-based sites above both normalized singleton thresholds. -/
def above (L : ℕ) (a b : ℝ) : Finset (ℕ × ℕ) :=
  (Ioc 0 L ×ˢ Ioc 0 L).filter fun z =>
    z.1 + z.2 ≤ L ∧ a * L < z.1 ∧ b * L < z.2

theorem mem_above {L x y : ℕ} {a b : ℝ} : (x,y) ∈ above L a b ↔
    0 < x ∧ 0 < y ∧ x + y ≤ L ∧ a * L < x ∧ b * L < y := by
  simp only [above, mem_filter, mem_product, mem_Ioc]
  exact ⟨fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨⟨h.1, by omega⟩,⟨h.2.1, by omega⟩⟩,h.2.2⟩⟩

/-- Translate the lower corner. The row indexed by `i` has exactly `i` sites. -/
private theorem triangle_exact (L : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let n := L - (⌊a * L⌋₊ + ⌊b * L⌋₊)
    (above L a b).card * 2 = n * (n - 1) := by
  let A := ⌊a * L⌋₊
  let B := ⌊b * L⌋₊
  let n := L - (A + B)
  have mem (x y : ℕ) : (x,y) ∈ above L a b ↔ x + y ≤ L ∧ A < x ∧ B < y := by
    rw [mem_above, ← Nat.floor_lt (by positivity : 0 ≤ a * L),
      ← Nat.floor_lt (by positivity : 0 ≤ b * L)]
    unfold A B
    omega
  have eq : (above L a b).card = ((range n).sigma fun i => range i).card := by
    apply card_bij' (fun z _ => ⟨L - B - z.1, z.2 - B - 1⟩)
      (fun z _ => (L - B - z.1, z.2 + B + 1))
    case hi =>
      rintro ⟨x,y⟩ h
      rw [mem] at h
      simp only [mem_sigma,mem_range,n]
      omega
    case hj =>
      rintro ⟨i,j⟩ h
      simp only [mem_sigma,mem_range,n] at h
      rw [mem]
      dsimp
      omega
    case left_inv =>
      rintro ⟨x,y⟩ h
      rw [mem] at h
      apply Prod.ext <;> dsimp <;> omega
    case right_inv =>
      rintro ⟨i,j⟩ h
      simp only [mem_sigma,mem_range,n] at h
      apply Sigma.ext
      · dsimp; omega
      · exact heq_of_eq (by dsimp; omega)
  rw [eq,card_sigma]
  simp only [card_range,sum_range_id_mul_two,n,A,B]

private theorem cast_cut (m n : ℕ) : ((m - n : ℕ) : ℝ) = max ((m : ℝ) - n) 0 := by
  rcases le_total n m with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h : (n : ℝ) ≤ m))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast h : (m : ℝ) ≤ n))]

/-- The two floors move the side length by less than two. This bound also
covers a clipped triangle, including a side of length zero. -/
theorem triangle_estimate (L : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let area : ℝ := max (1 - a - b) 0 ^ 2 / 2 * (L : ℝ) ^ 2
    area - L ≤ (above L a b).card ∧ ((above L a b).card : ℝ) ≤ area + 2 * L := by
  let n := L - (⌊a * L⌋₊ + ⌊b * L⌋₊)
  let x := max (1 - a - b) 0 * L
  have hn : (n : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L (⌊a * L⌋₊ + ⌊b * L⌋₊)
  have hx : 0 ≤ x := mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have lx : x ≤ n := by
    unfold x n
    rw [cast_cut,Nat.cast_add,max_mul_of_nonneg _ _ (Nat.cast_nonneg _),zero_mul]
    refine max_le_max ?_ le_rfl
    linarith only [Nat.floor_le (by positivity : 0 ≤ a * L), Nat.floor_le (by positivity : 0 ≤ b * L)]
  have rx : (n : ℝ) ≤ x + 2 := by
    unfold n
    rw [cast_cut,Nat.cast_add]
    have h := mul_le_mul_of_nonneg_right (le_max_left (1 - a - b) 0) (Nat.cast_nonneg L)
    apply max_le
    · unfold x
      linarith only [h, Nat.lt_floor_add_one (a * L), Nat.lt_floor_add_one (b * L)]
    · linarith only [hx]
  have eq : ((above L a b).card : ℝ) * 2 = (n : ℝ) * (n - 1 : ℝ) := by
    have e : ((above L a b).card : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast triangle_exact L ha hb
    rcases Nat.eq_zero_or_pos n with h | h
    · simpa only [h, Nat.cast_zero, zero_mul] using e
    rwa [Nat.cast_sub h, Nat.cast_one] at e
  have area : max (1 - a - b) 0 ^ 2 / 2 * (L : ℝ) ^ 2 = x ^ 2 / 2 := by unfold x; ring
  dsimp only
  rw [area]
  constructor
  · nlinarith only [eq, hn, pow_le_pow_left₀ hx lx 2, Nat.cast_nonneg L (α := ℝ)]
  · have h := mul_le_mul (sub_le_iff_le_add'.mpr rx : (n : ℝ) - x ≤ 2)
      (show (n : ℝ) + x ≤ 2 * L by linarith only [lx,hn]) (by positivity) (by norm_num)
    nlinarith only [eq,h,Nat.cast_nonneg n (α := ℝ)]

private theorem interval_estimate (L : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let len := max (b - a) 0 * L
    let n : ℝ := (Ioc ⌊a * L⌋₊ ⌊b * L⌋₊).card
    len - 1 ≤ n ∧ n ≤ len + 1 ∧ n ≤ L ∧ len ≤ L := by
  dsimp only
  rw [Nat.card_Ioc,cast_cut,max_mul_of_nonneg _ _ (Nat.cast_nonneg _),zero_mul]
  have h₁ := Nat.floor_le (by positivity : 0 ≤ a * L)
  have h₂ := Nat.floor_le (by positivity : 0 ≤ b * L)
  have h₃ := Nat.lt_floor_add_one (a * L)
  have h₄ := Nat.lt_floor_add_one (b * L)
  have h₅ := mul_le_of_le_one_left (Nat.cast_nonneg L) hb'
  refine ⟨sub_le_iff_le_add.mpr ?_, ?_, ?_, ?_⟩
  · rw [← sub_le_iff_le_add']
    apply (max_sub_max_le_max _ _ _ _).trans
    exact max_le (by linarith only [h₁,h₄]) (by norm_num)
  · rw [← sub_le_iff_le_add']
    apply (max_sub_max_le_max _ _ _ _).trans
    exact max_le (by linarith only [h₂,h₃]) (by norm_num)
  · exact max_le ((sub_le_self _ (Nat.cast_nonneg _)).trans (h₂.trans h₅)) (Nat.cast_nonneg _)
  · exact max_le (by linarith only [h₅,mul_nonneg ha (Nat.cast_nonneg L)]) (Nat.cast_nonneg _)

/-- Rectangles are open at each lower end and closed at each upper end. -/
def rectangle (L : ℕ) (a b c d : ℝ) : Finset (ℕ × ℕ) :=
  Ioc ⌊a * L⌋₊ ⌊b * L⌋₊ ×ˢ Ioc ⌊c * L⌋₊ ⌊d * L⌋₊

theorem mem_rectangle {L x y : ℕ} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : (x,y) ∈ rectangle L a b c d ↔
    (a * L < x ∧ (x : ℝ) ≤ b * L) ∧ (c * L < y ∧ (y : ℝ) ≤ d * L) := by
  rw [rectangle,mem_product,mem_Ioc,mem_Ioc,Nat.floor_lt (by positivity : 0 ≤ a * L),
    Nat.floor_lt (by positivity : 0 ≤ c * L),Nat.le_floor_iff (by positivity : 0 ≤ b * L),
    Nat.le_floor_iff (by positivity : 0 ≤ d * L)]

theorem rectangle_estimate (L : ℕ) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let area := max (b - a) 0 * max (d - c) 0 * (L : ℝ) ^ 2
    area - 2 * L ≤ (rectangle L a b c d).card ∧
      ((rectangle L a b c d).card : ℝ) ≤ area + 2 * L := by
  obtain ⟨x₁,x₂,x₃,x₄⟩ := interval_estimate L ha hb hb'
  obtain ⟨y₁,y₂,y₃,y₄⟩ := interval_estimate L hc hd hd'
  have u := mul_le_mul_of_nonneg_right x₁ (mul_nonneg (le_max_right (d - c) 0) (Nat.cast_nonneg L))
  have v := mul_le_mul_of_nonneg_right x₂ (mul_nonneg (le_max_right (d - c) 0) (Nat.cast_nonneg L))
  have w := mul_le_mul_of_nonneg_left y₁ (Nat.cast_nonneg (Ioc ⌊a * L⌋₊ ⌊b * L⌋₊).card (α := ℝ))
  have z := mul_le_mul_of_nonneg_left y₂ (Nat.cast_nonneg (Ioc ⌊a * L⌋₊ ⌊b * L⌋₊).card (α := ℝ))
  dsimp only
  rw [rectangle,card_product,Nat.cast_mul]
  constructor
  · linarith only [u,w,x₃,y₄]
  · linarith only [v,z,x₃,y₄]

#check triangle_estimate
#print axioms triangle_estimate
#check rectangle_estimate
#print axioms rectangle_estimate
end SliceCore.Block.Band.Lattice
