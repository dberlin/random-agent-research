module

public import PromiseSharpPrefix

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Suffix
open scoped Classical
variable {G q : ℕ} {k : Fin G → ℕ}

def dim (q : ℕ) (k : Fin G → ℕ) (r : Fin G) := q*k r
abbrev Class (G : ℕ) := Option (Fin G)
abbrev Index (q : ℕ) := Fin ((2^q:ℕ)^100)
abbrev Signs (G q : ℕ) := Class G × Index q

def level : Class G → ℕ
  | none => G-1
  | some i => i.val

def see (c : Class G) := univ.filter (fun i : Fin G => i.val ≤ level c)

def eps (q : ℕ) := ((2:ℝ)^q)⁻¹ ^ (30:ℕ)

structure Scale (q : ℕ) (k : Fin G → ℕ) : Prop where
  pos : 0 < G
  bins : G ≤ q
  lower : ∀ i, 4 ≤ k i
  upper : ∀ i, k i ≤ 2^q

lemma all_seen : see (none : Class G) = univ := by
  apply Finset.ext
  intro i
  unfold see
  rw [mem_filter]
  exact ⟨And.left,fun hi => ⟨hi,show i.val ≤ G-1 by omega⟩⟩

lemma see_some (i r : Fin G) : r ∈ see (some i) ↔ r ≤ i := by simp [see,level]

namespace Scale
variable (s : Scale q k)
include s

lemma qpos : 1 ≤ q := s.pos.trans_le s.bins

lemma large : 2 ≤ (2:ℕ)^q := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) s.qpos

lemma wires : Fintype.card (Signs G q) ≤ 2^(2*(51*q)) := by
  simp only [Signs,Class,Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  have g : G+1 ≤ 2^q := (Nat.succ_le_succ s.bins).trans (Nat.lt_two_pow_self (n:=q))
  calc
    _ ≤ 2^q*(2^q:ℕ)^100 := Nat.mul_le_mul_right _ g
    _ = 2^(101*q) := by rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma space (r : Fin G) : 2+2*(51*q)*(k r/500) < dim q k r := by
  have tiny : 2+102*(k r/500) < k r := by have := s.lower r; omega
  have a := Nat.mul_lt_mul_of_pos_left tiny s.qpos
  unfold dim
  calc
    _ ≤ q*(2+102*(k r/500)) := by
      rw [mul_add,show 2*(51*q)*(k r/500) = q*(102*(k r/500)) by ring]
      exact Nat.add_le_add_right (by have := s.qpos; omega) _
    _ < _ := a

lemma length : size (dim q k) ≤ ((2:ℕ)^q)^3 := by
  have qd := (Nat.lt_two_pow_self (n:=q)).le
  calc
    size (dim q k) = ∑ i : Fin G, Fintype.card (Fin (dim q k i)) :=
      Fintype.card_sigma (α:=fun i => Fin (dim q k i))
    _ = ∑ i : Fin G, q*k i := by
      apply sum_congr rfl
      intro i _
      exact Fintype.card_fin (dim q k i)
    _ ≤ ∑ _ : Fin G, 2^q*2^q := sum_le_sum fun i _ => Nat.mul_le_mul qd (s.upper i)
    _ = G*(2^q*2^q) := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    _ ≤ 2^q*(2^q*2^q) := Nat.mul_le_mul_right _ (s.bins.trans qd)
    _ = _ := by ring

lemma concentration : 2*(size (dim q k):ℝ)+2 ≤ Fintype.card (Index q)*(eps q)^2/2 := by
  let d : ℝ := 2^q
  have ge : 2 ≤ d := by unfold d; exact_mod_cast s.large
  have len : (size (dim q k):ℝ) ≤ d^3 := by unfold d; exact_mod_cast s.length
  have p : 1 ≤ d := by linarith
  have room : 8*d^3 ≤ d^40 := by
    calc
      _ ≤ d^3*d^3 := mul_le_mul_of_nonneg_right (by
        have cube := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) ge 3
        norm_num at cube
        exact cube) (by positivity)
      _ = d^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ p (by decide)
  have de : (Fintype.card (Index q):ℝ)*(eps q)^2 = d^40 := by
    have nz : d ≠ 0 := by linarith
    simp only [Index,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,eps]
    change d^100 * (d⁻¹ ^ 30)^2 = d^40
    rw [← pow_mul d⁻¹ 30 2,inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ nz),
      ← pow_add,show (40:ℕ)+30*2 = 100 by decide]
  rw [de]
  linarith [one_le_pow₀ (n:=3) p]

lemma eps_small : eps q < 1 := by
  have ge : (2:ℝ) ≤ 2^q := by exact_mod_cast s.large
  unfold eps
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by decide)

end Scale
end PartialComposition.Sharp
