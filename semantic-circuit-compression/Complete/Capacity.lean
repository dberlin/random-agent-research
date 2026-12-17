module
public import Normalize
@[expose] public section
namespace BinaryBound
open Finset

/-- Catalan convolution, tabulated in order of increasing argument. -/
def cat : ℕ → ℕ
  | 0 => 1
  | k+1 => ∑ i ∈ (range (k+1)).attach, cat i.val * cat (k-i.val)
termination_by k => k
decreasing_by
  all_goals have := mem_range.mp i.property; omega

@[simp] theorem cat_zero : cat 0 = 1 := by rw [cat]
theorem cat_succ (k : ℕ) : cat (k+1) = ∑ i ∈ range (k+1), cat i * cat (k-i) := by
  rw [cat]; exact sum_attach _ (fun i => cat i * cat (k-i))

/-- Bottom-up recurrence. `cat` is the specification; compiled calls use
the table below rather than recursively recomputing the convolution. -/
def tableau : ℕ → List ℕ
  | 0 => [1]
  | k+1 =>
    let a := tableau k
    a ++ [∑ i ∈ range (k+1), a[i]?.getD 0 * a[k-i]?.getD 0]

theorem tableau_eq (k : ℕ) : tableau k = (List.range (k+1)).map cat := by
  induction k with
  | zero => simp [tableau]
  | succ k ih =>
    rw [tableau,ih]
    conv_rhs => rw [List.range_succ,List.map_append,List.map_singleton,cat_succ]
    congr 2
    apply sum_congr rfl; intro i hi
    have h := mem_range.mp hi
    simp [h,show k-i<k+1 by omega]

def fastCat (k : ℕ) := (tableau k)[k]?.getD 0

@[csimp] theorem cat_impl : cat = fastCat := by
  funext k; simp [fastCat,tableau_eq]

theorem cat_pos (k : ℕ) : 0 < cat k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cat_succ, sum_range_succ']; simp; omega

theorem cat_budget (k : ℕ) : ∑ i ∈ range (k+1), (cat i : ℚ)/4^i ≤ 2 := by
  let a : ℕ → ℚ := fun i => cat i / (4:ℚ)^i
  change ∑ i ∈ range (k+1), a i ≤ 2
  have pos (i) : 0 ≤ a i := by unfold a; positivity
  induction k with
  | zero => simp [a]
  | succ k ih =>
    have conv (i) : 4 * a (i+1) = ∑ j ∈ range (i+1), a j * a (i-j) := by
      unfold a; rw [cat_succ,Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      apply sum_congr rfl; intro j h
      rw [Nat.cast_mul,div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp h)), pow_succ]
      ring
    let b := ∑ i ∈ range (k+1), a i
    have step : 4 * (∑ i ∈ range (k+1), a (i+1)) ≤ b * b := by
      rw [mul_sum]; unfold b; rw [sum_mul]
      have e : (∑ i ∈ range (k+1), ∑ j ∈ range (i+1), a j * a (i-j)) =
          ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), if j ≤ i then a j * a (i-j) else 0 := by
        apply sum_congr rfl; intro i hi; rw [← sum_filter]
        congr 1; ext j; simp; have := mem_range.mp hi; omega
      simp_rw [conv]; rw [e,sum_comm]
      apply sum_le_sum; intro j hj
      rw [mul_sum, ← sum_filter]
      have eq : {i ∈ range (k+1) | j ≤ i} = (range (k+1-j)).image (j+·) := by
        ext i; simp; constructor
        · rintro ⟨h,g⟩; exact ⟨i-j,by omega,by omega⟩
        · rintro ⟨x,h,rfl⟩; omega
      rw [eq,sum_image (by intro x _ y _ h; exact Nat.add_left_cancel h)]
      simp only [Nat.add_sub_cancel_left]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => mul_nonneg (pos _) (pos _))
    rw [sum_range_succ']
    have hb : 0 ≤ b := sum_nonneg fun i _ => pos i
    have h2 : b ≤ 2 := ih
    have z : a 0=1 := by simp [a]
    nlinarith

theorem cat_upper (k : ℕ) : cat k ≤ 2*4^k := by
  have t := (single_le_sum (f:=fun i => (cat i:ℚ)/4^i) (fun i _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_self k))).trans (cat_budget k)
  exact_mod_cast (div_le_iff₀ (by positivity)).mp t

/-- We reserve 38 points for an ordinary reference and 44 for a reference
past the cut. This pays for one fewer constrained edge in the label code. -/
def alphabet (cut d : ℕ) := 19*d + 3*(d-cut)

def volume (cut d k : ℕ) := ∏ i ∈ range k, alphabet cut (d+i)

def cross (cut d k : ℕ) := d < cut ∧ cut < d+k
instance (cut d k) : Decidable (cross cut d k) := by unfold cross; infer_instance

def overhead (cut d k : ℕ) := if cross cut d k then k+1 else 1

def capacity (cut d k : ℕ) := 2 * cat k * volume cut d (k+1) * overhead cut d k

variable {c d k i j : ℕ}

theorem alphabet_mono (c : ℕ) : Monotone (alphabet c) := by
  intro i j h; unfold alphabet; omega

theorem volume_mono (c k : ℕ) (h : i ≤ j) : volume c i k ≤ volume c j k := by
  apply prod_le_prod
  intro x _; exact alphabet_mono c (by omega)

theorem overhead_pos (c d k) : 0 < overhead c d k := by unfold overhead; split <;> omega

theorem capacity_pos (c k) (h : 0<d) : 0 < capacity c d k := by
  have v : 0 < volume c d (k+1) := prod_pos fun i _ => by unfold alphabet; omega
  have := cat_pos k; have := overhead_pos c d k
  unfold capacity; positivity

/-- A split with equal sizes and no cut crossing shares its incoming
stock. Distinct subtrees are encoded in a triangular region. -/
def paired (c d i j : ℕ) := i=j ∧ ¬cross c d (i+j+1)
instance (c d i j) : Decidable (paired c d i j) := by unfold paired; infer_instance

def share (c d i j : ℕ) := 2 * cat i * cat j * volume c d (i+j+2) * overhead c d (i+j+1)

def block (c d i j : ℕ) :=
  if i < j then 0 else if paired c d i j then share c d i j
  else capacity c d i * capacity c (d+i) j

theorem overhead_split (c d i j) :
    overhead c d i * overhead c (d+i) j ≤ overhead c d (i+j+1) := by
  unfold overhead cross; split_ifs <;> (try simp only [Nat.mul_one, Nat.one_mul]) <;> omega

theorem volume_split (c d i j) :
    volume c d (i+1) * volume c (d+i) (j+1) ≤ volume c d (i+j+2) := by
  have e : volume c d (i+j+2) = volume c d (i+1) * volume c (d+i+1) (j+1) := by
    unfold volume; rw [show i+j+2=i+1+(j+1) by omega, prod_range_add]
    simp [Nat.add_assoc]
  rw [e]; exact Nat.mul_le_mul_left _ (volume_mono _ _ (by omega))

theorem block_le (c d i j) : block c d i j + block c d j i ≤ share c d i j + share c d j i := by
  have symm : share c d i j = share c d j i := by unfold share; rw [Nat.add_comm i j]; ring
  have ord (x y) : capacity c d x * capacity c (d+x) y ≤ 2 * share c d x y := by
    unfold capacity share
    have t := Nat.mul_le_mul (volume_split c d x y) (overhead_split c d x y)
    convert Nat.mul_le_mul_left (4*cat x*cat y) t using 1 <;> ring
  rcases lt_trichotomy i j with h|rfl|h
  · rw [symm, block, ite_eq_left h, block, ite_eq_right (by omega), ite_eq_right (by unfold paired; omega),zero_add,← two_mul]
    exact ord _ _
  · simp only [block,lt_self_iff_false,ite_false]
    suffices (if paired c d i i then share c d i i else capacity c d i * capacity c (d+i) i) ≤ share c d i i from Nat.add_le_add this this
    split
    · exact le_rfl
    next h =>
      have t : cross c d (i+i+1) := by unfold paired at h; tauto
      have u : 2*(overhead c d i * overhead c (d+i) i) ≤ overhead c d (i+i+1) := by
        unfold overhead; rw [ite_eq_left t]; unfold cross at *; split_ifs <;> (try simp only [Nat.one_mul,Nat.mul_one]) <;> omega
      have q := Nat.mul_le_mul_left (2*cat i*cat i) (Nat.mul_le_mul (volume_split c d i i) u)
      unfold capacity share; convert q using 1 <;> ring
  · rw [← symm, block, ite_eq_right (by omega), ite_eq_right (by unfold paired; omega), block, ite_eq_left h,add_zero,← two_mul]
    exact ord _ _

def offset (c d k t : ℕ) := ∑ i ∈ range t, block c d i (k-i)

theorem capacity_split (c d k) : offset c d k (k+1) ≤ capacity c d (k+1) := by
  have refl (f : ℕ → ℕ → ℕ) : (∑ i ∈ range (k+1), f (k-i) i) = ∑ i ∈ range (k+1), f i (k-i) := by
    rw [← sum_range_reflect (fun i => f i (k-i)) (k+1)]
    apply sum_congr rfl; intro i h; have := mem_range.mp h; simp [Nat.sub_sub_self (by omega : i ≤ k)]
  have h := sum_le_sum (s:=range (k+1)) (fun i _ => block_le c d i (k-i))
  rw [sum_add_distrib,sum_add_distrib,refl (block c d),refl (share c d)] at h
  have eq : (∑ i ∈ range (k+1), share c d i (k-i)) = capacity c d (k+1) := by
    unfold capacity; rw [cat_succ,mul_sum,sum_mul,sum_mul]
    apply sum_congr rfl; intro i hi
    unfold share; have := mem_range.mp hi; rw [Nat.add_sub_of_le (by omega : i ≤ k)]; ring
  rw [eq] at h; unfold offset; omega
end BinaryBound
