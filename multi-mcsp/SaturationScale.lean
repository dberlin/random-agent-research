module

public import Recovery
public import LookupAtLength

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Filter

def blocks (B : ℕ) := 1024*B^2
def shore (B : ℕ) := blocks B * 2^B
def vertices (B : ℕ) := shore B + shore B
abbrev columns (B : ℕ) := width (vertices B) (shore B) (blocks B)
def digits (B : ℕ) := Nat.clog 2 (blocks B)
def logarithm (B : ℕ) := Real.logb 2 (columns B)

abbrev Naming (B : ℕ) := Labels (shore B) (blocks B) (2^B) (vertices B)
abbrev Instance (B : ℕ) := Index (shore B) (blocks B) (2^B) (columns B)

theorem names (B : ℕ) : Nonempty (Naming B) := labels_exist _ _

theorem block_lower {B : ℕ} (hb : 0 < B) : 1024*B ≤ blocks B := by
  unfold blocks; exact Nat.mul_le_mul_left _ (by nlinarith)

theorem digits_bound (B : ℕ) : digits B ≤ 10+2*Nat.clog 2 B := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,Nat.mul_comm 2 (Nat.clog 2 B),pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) _)

theorem digits_cap (B : ℕ) : blocks B ≤ 2^(digits B) := Nat.le_pow_clog (by decide) _

theorem volume {B : ℕ} (hb : 0 < B) :
    2^B ≤ shore B ∧ 2 ≤ vertices B ∧ (aux (vertices B)).card ≤ 1024*shore B ∧
    shore B * blocks B ≤ columns B ∧ columns B ≤ 2^(B+2*digits B+1) := by
  have a := block_lower hb
  have c : 2^B ≤ shore B := Nat.le_mul_of_pos_left _ (by omega : 0 < blocks B)
  have n : 2 ≤ vertices B := by
    unfold vertices
    have : (0:ℕ) < 2^B := by positivity
    omega
  have auxSize : (aux (vertices B)).card ≤ 1024*shore B :=
    (aux_spec n).2.trans_eq (by unfold vertices; ring)
  have big : 1024*shore B ≤ shore B * blocks B := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨c,n,auxSize,Nat.le_add_left _ _,?_⟩
  calc
    columns B ≤ shore B * blocks B * 2 := by unfold columns width; omega
    _ = 2^B * (blocks B)^2 * 2 := by unfold shore; ring
    _ ≤ 2^B * (2^(digits B))^2 * 2 := by gcongr; exact digits_cap B
    _ = _ := by rw [← pow_mul,← pow_add,← pow_succ,Nat.mul_comm (digits B) 2]

theorem scales {B : ℕ} (hb : 0 < B) : 2^B ≤ columns B ∧ B*shore B ≤ columns B ∧
    Nat.clog 2 (vertices B) ≤ B+digits B+1 ∧ Nat.clog 2 (columns B) ≤ B+2*digits B+1 := by
  obtain ⟨c,_,_,lo,hi⟩ := volume hb
  have a := block_lower hb
  have gain : B*shore B ≤ columns B := by
    rw [mul_comm]; exact (Nat.mul_le_mul_left _ (by omega : B ≤ blocks B)).trans lo
  refine ⟨c.trans ((Nat.le_mul_of_pos_left _ hb).trans gain),gain,?_,Nat.clog_le_of_le_pow hi⟩
  apply Nat.clog_le_of_le_pow
  rw [pow_succ,pow_add,vertices,← two_mul,mul_comm 2,shore,mul_comm (blocks B)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (digits_cap B))

theorem grows : Tendsto columns atTop atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [eventually_ge_atTop (k+1)] with B hB
  exact (show k ≤ B by omega).trans (Nat.lt_two_pow_self.le.trans (scales (by omega : 0 < B)).1)

theorem log_bounds {B : ℕ} (hb : 0 < B) :
    (B:ℝ) ≤ logarithm B ∧ logarithm B ≤ (B:ℝ) + 2*digits B + 1 := by
  have lo := (scales hb).1
  have hi := (volume hb).2.2.2.2
  have pos : 0 < columns B := lt_of_lt_of_le (by positivity) lo
  unfold logarithm
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
    exact_mod_cast lo
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      show (B:ℝ)+2*digits B+1 = ((B+2*digits B+1 : ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast]
    exact_mod_cast hi

/-- For every ordering, the joint optimum lies in [m,m+c]. -/
theorem joint {B : ℕ} (hb : 0 < B) (v : Naming B) (x : Instance B) :
    Fits (univ.image (orderedColumns v x)) (columns B + shore B) ∧
      ∀ s, Fits (univ.image (orderedColumns v x)) s → columns B ≤ s := by
  have hn := (volume hb).2.1
  rw [section_set v x]
  refine ⟨affordable hn v x.1,fun s h => ?_⟩
  obtain ⟨_,_,budget⟩ := (exact_cost (code_separates _) (simple v x.1) (aux_spec hn).1 s).mp h
  rw [size] at budget
  unfold columns width
  omega

/-- A common vanishing allowance for address width, recovery loss and
    the charged lower-order gates. The constant may be arbitrarily large. -/
theorem negligible (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, (K:ℝ)*((digits B:ℝ)+1) ≤ ε*B := by
  obtain ⟨z,hz⟩ := exists_nat_gt (13*(K:ℝ)/ε)
  filter_upwards [eventually_gt_atTop (2^(2*z+4)),eventually_gt_atTop 1] with B big hb
  have cap := Lookup.clog_small z big
  have one : 1 ≤ Nat.clog 2 B := Nat.clog_pos (by decide) hb
  have bits : digits B+1 ≤ 13*Nat.clog 2 B := by have := digits_bound B; omega
  have coeff := (div_lt_iff₀ hε).mp hz
  calc
    _ ≤ (K:ℝ)*(13*Nat.clog 2 B) := mul_le_mul_of_nonneg_left (by exact_mod_cast bits) (by positivity)
    _ = 13*(K:ℝ)*Nat.clog 2 B := by ring
    _ ≤ (z*ε)*Nat.clog 2 B := mul_le_mul_of_nonneg_right coeff.le (by positivity)
    _ = ε * ↑(z*Nat.clog 2 B) := by rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) hε.le

end Multi.OrderedFamily.Saturation
