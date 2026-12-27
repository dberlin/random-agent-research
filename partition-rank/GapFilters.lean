module

public import GapBridge
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {F : Type*} [Field F] {D G : Type} [Fintype G] [DecidableEq G] {h k : ℕ}

omit [DecidableEq G] in
/-- A scalar summand that reads only the indicated letters. -/
theorem restricted (s : Finset D) (f : (D → G) → (D → G) → F)
    (dep : ∀ i j u, (∀ x ∈ s, i x = j x) → f i u = f j u) :
    Rect (fun _ _ => True) f ((Fintype.card G:ℝ)^s.card) := by
  let R (i : D → G) (x : s) := i x
  let g (v : s → G) (u : D → G) := f (fun x => if hx : x ∈ s then v ⟨x,hx⟩ else u x) u
  refine ((Rect.rows R g (P := fun _ _ => True) (by simp)).mono (by simp)).cong ?_
  intro i j
  exact dep _ _ _ (fun x hx => by simp [hx,R])

theorem scalar_budget (n : ℝ) (hn : 16 ≤ n) (hk : k = 2*h+1) :
    2^k * n^h ≤ n^k/4 := by
  subst k
  rw [pow_succ,pow_succ,pow_mul,pow_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  have hn' : 0 ≤ n := by linarith
  have le : (2^2*n)^h ≤ (n^2)^h := pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [mul_pow] at le
  rw [mul_right_comm _ 2, mul_assoc _ 2]
  exact mul_le_mul le (by linarith) (by norm_num) (by positivity)

theorem choose_rank (ng : 16 ≤ Fintype.card G) (hk : k = 2*h+1) :
    Rect (fun _ _ => True) (fun i j : Words k G => ((agree univ i j).card.choose h : F))
      ((Fintype.card G:ℝ)^k/4) := by
  let S := (univ : Finset (Fin k)).powersetCard h
  let g (s : Finset (Fin k)) (i j : Words k G) : F := if ∀ x ∈ s, i x = j x then 1 else 0
  have hs := Rect.sum S g (fun _ => (Fintype.card G:ℝ)^h) (P := fun _ _ => True) (by
    intro s hs
    rw [← (mem_powersetCard.mp hs).2]
    apply restricted
    intro i j u eq
    unfold g
    exact if_congr (forall_congr' fun x => forall_congr' fun hx => by rw [eq x hx]) rfl rfl)
  refine (hs.mono ?_).cong ?_
  · rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ (scalar_budget _ (by exact_mod_cast ng) hk)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [S,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_two_pow k h
  intro i j
  have eq : S.filter (fun s => ∀ x ∈ s, i x = j x) = (agree univ i j).powersetCard h := by
    ext s; simp only [mem_filter,S,mem_powersetCard,agree,subset_iff,mem_univ,true_and]; tauto
  unfold g
  rw [← sum_filter,eq,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]

variable {a : ℕ}

theorem choose_step (hz : (2:F) = 0) (hq : h+1 = 2^a) (s : ℕ) :
    (((2^a+s).choose h : ℕ) : F) = s.choose h := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum,
    sum_eq_single 0]
  · simp
  · intro i hi ne
    have hi' := mem_range.mp hi
    obtain ⟨d,hd⟩ := Nat.prime_two.dvd_choose_pow (n := a) ne (by omega)
    simp [hd,hz]
  · simp

theorem choose_layer (hz : (2:F) = 0) (hq : h+1 = 2^a) (s : ℕ) (le : s ≤ 2*h) :
    (s.choose h : F) = if s = h then 1 else 0 := by
  rcases lt_trichotomy s h with lt | eq | gt
  · simp [Nat.choose_eq_zero_of_lt lt,lt.ne]
  · simp [eq]
  · have e : s = 2^a + (s - 2^a) := by omega
    rw [ite_eq_right gt.ne',e,choose_step hz hq,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem choose_diagonal (hz : (2:F) = 0) (hq : h+1 = 2^a) :
    ((2*h+1).choose h : F) = 1 := by
  rw [show 2*h+1 = 2^a+h by omega,choose_step hz hq,Nat.choose_self,Nat.cast_one]

end PureWords.Gap
end
