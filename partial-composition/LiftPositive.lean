module

public import LiftPattern
public import MarginTail

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open scoped Classical
variable {I : Type} [Fintype I] {f : Promise (Cube I)}

lemma fixed_amplification {η : ℝ} (lo : 0 < η) (hi : η ≤ 1) {s : ℕ} (hs : 3/η^2 ≤ s) :
    bdeg f ≤ s * degreeAt f η := by
  obtain ⟨p,hp,d,h⟩ := SmallError.optimal (ordinary I) f (show 0 ≤ (1-η)/2 by linarith)
  rw [show 1-2*((1-η)/2) = η by ring] at h
  refine minimum (p:=fun x => MarginWalk.majority s (p x)) ⟨MarginWalk.degree hp s 0,
    fun x => MarginWalk.bounded _ _ (d x),fun x b e => ?_⟩
  have a := h x b e
  have u := abs_le.mp (d x)
  cases b <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul] at a ⊢
  · have y := MarginWalk.sufficient lo a (by linarith) hs
    have he := MarginWalk.odd s 0 (p x)
    rw [neg_zero] at he
    exact y.trans_eq he
  · exact MarginWalk.sufficient lo a u.2 hs

private lemma legal_of_positive (p : 0 < bdeg f) : ∃ z b, f z = some b := by
  by_contra! e
  exact (not_le_of_gt p) (minimum (B:=ordinary I) (f:=f) (p:=fun _ => 0)
    ⟨Deg.const 0,fun _ => by norm_num,fun z b hb => (e z b hb).elim⟩)

private lemma dimension_bound {s N d r : ℕ} (hs : 0 < s)
    (h : N < 2^68*d) (hr : d ≤ s*r) :
    2*(N/(2^68*s*2)) ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^68*s by positivity)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_div_le N _).trans (h.le.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hr))

private lemma transfer_margin {α η : ℝ} {q : ℕ} (hη : 0 < η) (ha : η < α)
    (lp : 0 < loss α η) (hf : 0 < bdeg f) (k : 2*q ≤ degreeAt f η)
    {R : Matrix (Alice I (Fin 2)) (Bob I (Fin 2)) ℝ} (v : Valid f α R) :
    loss α η * (2:ℝ)^q ≤ gamma₂ R ∧
      (loss α η)^2 * (2:ℝ)^(2*q) ≤ (Module.finrank ℝ (Submodule.span ℝ (Set.range R.col)):ℝ) := by
  have pw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k
  obtain ⟨a,b⟩ := pattern_lower hη ha (legal_of_positive hf) (by decide : 0 < Fintype.card (Fin 2)) v
  rw [Fintype.card_fin,Nat.cast_ofNat] at a b
  rw [Matrix.rank_eq_finrank_span_cols] at b
  refine ⟨(mul_le_mul_of_nonneg_left ?_ lp.le).trans a,
    (mul_le_mul_of_nonneg_left pw (sq_nonneg _)).trans b⟩
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul,mul_comm]
  exact pw

/-- The constants are chosen before the dimension, function and matrix.
    In particular the same constants work for both total OR extensions. -/
theorem positive_margin {α : ℝ} (pos : 0 < α) (unit : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, 0 < C ∧ ∀ (N : ℕ) (f : Promise (Cube (Fin N))),
      N < 2^68 * bdeg f → ∀ R : Matrix (Alice (Fin N) (Fin 2)) (Bob (Fin N) (Fin 2)) ℝ,
      Valid f α R → c * (2:ℝ)^(N/C) ≤ gamma₂ R ∧ c^2 * (2:ℝ)^(2*(N/C)) ≤ (R.rank:ℝ) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (3/(α/2)^2)
  have p : 0 < s := by exact_mod_cast (show (0:ℝ) < s from lt_trans (by positivity) hs)
  let C := 2^68*s*2
  have cp : 0 < C := by unfold C; positivity
  have hη : 0 < α/2 := by positivity
  have ha : α/2 < α := by linarith
  have lp : 0 < loss α (α/2) := div_pos (sub_pos.mpr ha) (by positivity)
  refine ⟨loss α (α/2),lp,C,cp,fun N g d R v => ?_⟩
  have dg : 0 < bdeg g := Nat.pos_of_ne_zero fun z => by simp [z] at d
  have l := fixed_amplification (f:=g) hη (by linarith) hs.le
  rw [Matrix.rank_eq_finrank_span_cols]
  exact transfer_margin (q:=N/C) hη ha lp dg (dimension_bound p d l) v

end PartialComposition.Pattern
