module

public import PromiseExtractionControl

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

variable {I : Type} [Fintype I] {w : I → ℕ} {D : ℕ}

/-- Offset 34 absorbs the two absolute losses 3^12 and 16384. -/
def charge : ℕ := 2^35

def bucket (D a : ℕ) := min (Nat.log 2 a - 34) (Nat.log 2 D + 1)

def occupied (w : I → ℕ) := univ.image fun i => Nat.log 2 (w i)

def stages (D : ℕ) (w : I → ℕ) := (univ.image fun i => bucket D (w i)).erase 0

def depth (D j : ℕ) := D/2^j

lemma card_stages (D : ℕ) (w : I → ℕ) : (stages D w).card ≤ (occupied w).card := by
  let f (k : ℕ) := min (k-34) (Nat.log 2 D+1)
  have e : (univ.image fun i => bucket D (w i)) = (occupied w).image f := by
    rw [occupied,image_image]; rfl
  rw [stages,e]
  exact (card_erase_le ..).trans card_image_le

lemma cheap {a : ℕ} (h : bucket D a = 0) : a ≤ charge := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  unfold bucket at h
  exact t.le.trans (Nat.pow_le_pow_right (by decide) (by omega : Nat.log 2 a + 1 ≤ 35))

lemma tariff {a j : ℕ} (pos : 0 < j) (h : bucket D a = j) (p : 0 < a) :
    3^12 * (16384 * 2^j - 1) < a := by
  have low : 34+j ≤ Nat.log 2 a := by unfold bucket at h; omega
  have le := (Nat.pow_le_pow_right (by decide : 0 < 2) low).trans (Nat.pow_log_le_self 2 p.ne')
  rw [pow_add] at le
  have := pow_pos (by decide : 0 < (2:ℕ)) j
  norm_num at le ⊢
  omega

lemma depth_bound {j : ℕ} (hi : Nat.log 2 D + 1 ≤ j) : depth D j = 0 :=
  Nat.div_eq_of_lt ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).trans_le
    (Nat.pow_le_pow_right (by decide) hi))

lemma wire_cap {a j : ℕ} (h : bucket D a = j) (used : depth D j ≠ 0) : a ≤ 2^j * charge := by
  have low : j < Nat.log 2 D+1 := lt_of_not_ge fun hi => used (depth_bound hi)
  rw [charge,← pow_add]
  apply (Nat.lt_pow_succ_log_self (by decide : 1<2) a).le.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold bucket at h
  omega

lemma stage_pos {j : ℕ} (hj : j ∈ stages D w) : 0 < j :=
  Nat.pos_of_ne_zero (mem_erase.mp hj).1

lemma stage_limit {j : ℕ} (hj : j ∈ stages D w) : j ≤ Nat.log 2 D+1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_erase.mp hj).2
  exact min_le_right ..

lemma depth_drop (dp : 0 < D) {j k : ℕ} (lt : j < k) (cap : k ≤ Nat.log 2 D+1) :
    depth D k < depth D j := by
  have pos : 0 < depth D j := Nat.div_pos
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ Nat.log 2 D by omega)).trans
      (Nat.pow_log_le_self 2 dp.ne')) (by positivity)
  have e : depth D k ≤ depth D j/2 := by
    rw [depth,depth,Nat.div_div_eq_div_mul,← pow_succ]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) lt) (by positivity)
  omega

lemma depth_inj (D : ℕ) (w : I → ℕ) : Set.InjOn (depth D) (stages D w) := by
  intro j hj k hk eq
  by_cases dp : 0 < D
  case neg =>
    have zero : D = 0 := by omega
    have l := stage_limit hj
    have u := stage_limit hk
    have := stage_pos hj
    have := stage_pos hk
    simp only [zero,Nat.log_zero_right] at l u
    omega
  rcases lt_trichotomy j k with h|h|h
  · exact ((depth_drop dp h (stage_limit hk)).ne eq.symm).elim
  · exact h
  exact ((depth_drop dp h (stage_limit hj)).ne eq).elim

end PartialComposition.BinExtraction
