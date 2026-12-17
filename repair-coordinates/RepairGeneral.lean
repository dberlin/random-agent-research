import HeavyFibers
import RepairCube

/-! Linear-in-log-density certificates in every fixed degree. The polynomial
must be supported on the zero set, and hit a prescribed dense part of it. -/
namespace Repair
open Finset
noncomputable section
open scoped Classical

def cutoff (d L a : ℕ) := 2^d * L + d + 1 + (2*a+2)

def stepCost (d L a : ℕ) := L + (cutoff d L a * branches d + 1) * d

def budget : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => stepCost (d+1) (budget d (2*a+1)) a

def coeff : ℕ → ℕ
  | 0 => 0
  | d+1 => stepCost (d+1) (2 * coeff d) 0

theorem budget_bound (d a : ℕ) : budget d a ≤ coeff d * (a+1) := by
  induction d generalizing a with
  | zero => simp [budget]
  | succ d ih =>
    rw [budget, coeff]
    have hl : budget d (2*a+1) ≤ 2 * coeff d * (a+1) := by
      apply (ih _).trans; exact le_of_eq (by ring)
    have hb : cutoff (d+1) (budget d (2*a+1)) a ≤ cutoff (d+1) (2 * coeff d) 0 * (a+1) := by
      unfold cutoff
      nlinarith [Nat.mul_le_mul_left (2^(d+1)) hl]
    have ht := Nat.mul_le_mul_right (d+1) (Nat.add_le_add
      (Nat.mul_le_mul_right (branches (d+1)) hb) (show 1 ≤ a + 1 by omega))
    unfold stepCost
    exact (Nat.add_le_add hl ht).trans (le_of_eq (by ring))

variable {V U : Type} [AddCommGroup V] [Fintype V] [AddCommGroup U] [Module 𝔽 U] [Fintype U]

private theorem propagate {d L a : ℕ} {F : V → U} {p : V → 𝔽} (h : V)
    (hf : Deg d F) (hp : Deg L p) (hz : ∀ x, p x ≠ 0 → diff F h x = 0)
    (he : (2:ℝ)^(cutoff d L a) * mass (fun x => F (x+h) = F x ∧
      ¬ Heavy F (cutoff d L a) (F x)) ≤ (2:ℝ)^(2*a+2) * vol V) :
    ∃ q : V → 𝔽, Deg ((cutoff d L a * branches d + 1)*d) q ∧
      ∀ x, p x ≠ 0 → (q x ≠ 0 ↔ F x = 0) := by
  let b := cutoff d L a
  let G := univ.filter (Heavy F b)
  have hm : mass (misses F p G) ≤ mass (fun x => F (x+h) = F x ∧ ¬ Heavy F b (F x)) := by
    apply sum_le_sum; intro x _
    by_cases hx : misses F p G x
    · have ht : F (x+h) = F x ∧ ¬ Heavy F b (F x) :=
        ⟨sub_eq_zero.mp (hz x hx.1), fun hy => hx.2 (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
      simp [wt,hx,ht]
    · rw [show wt (misses F p G x) = 0 by simp [wt,hx]]
      unfold wt; split <;> norm_num
  have hu : (2:ℝ)^(2^d * L + d) * mass (misses F p G) < vol V := by
    have hh := (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2^b by positivity)).trans he
    unfold b cutoff at hh
    rw [pow_add,pow_succ,mul_comm _ ((2:ℝ)^(2*a+2)),mul_assoc] at hh
    have H := le_of_mul_le_mul_left hh (show (0:ℝ) < 2^(2*a+2) by positivity)
    linarith [show 0 < vol V by unfold vol; positivity]
  have ht : (expand d G).card < 2^(b * branches d + 1) := by
    have H := (expansion_bound d G).trans (Nat.pow_le_pow_left (heavy_card F b) _)
    rw [← pow_mul] at H
    exact H.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))
  obtain ⟨q,hq,hq'⟩ := separate_outputs hf _ ht
  exact ⟨q,hq,fun x hx => hq' x (cube_values hf hp hu x hx)⟩

/-- The strengthened conclusion (meeting the target, not just being nonzero)
is what lets us use a derivative certificate on the original system. -/
theorem all_cert {d : ℕ} {F : V → U} (hf : Deg d F) (S : V → Prop) (a : ℕ)
    (hs : ∀ x, S x → F x = 0) (hd : vol V ≤ (2:ℝ)^a * mass S) :
    ∃ p : V → 𝔽, Deg (budget d a) p ∧ (∃ x, S x ∧ p x ≠ 0) ∧ ∀ x, p x ≠ 0 → F x = 0 := by
  induction d generalizing F S a with
  | zero =>
    have hn : ∃ x, S x := by
      by_contra! h
      have hv : 0 < vol V := by unfold vol; positivity
      exact hv.not_ge (by simpa [mass,wt,h] using hd)
    obtain ⟨x,hx⟩ := hn
    exact ⟨_,deg_const _ (1:𝔽),⟨x,hx,one_ne_zero⟩,fun y _ => (hf y x).trans (hs x hx)⟩
  | succ d ih =>
    let L := budget d (2*a+1)
    let b := cutoff (d+1) L a
    obtain ⟨h,hg,he⟩ := good_shift F S a b hd
    have hzero (x : V) (hx : S x ∧ S (x+h)) : diff F h x = 0 := by
      simp [diff,hs x hx.1,hs _ hx.2]
    obtain ⟨p,hp,⟨x,⟨hx,_⟩,hpx⟩,hz⟩ := ih (hf h) _ (2*a+1) hzero hg
    obtain ⟨q,hq,hsep⟩ := propagate (a := a) h hf hp hz he
    refine ⟨_,hp.mul hq,⟨x,hx,mul_ne_zero hpx ((hsep _ hpx).mpr (hs x hx))⟩,?_⟩
    exact fun y hy => (hsep y (left_ne_zero_of_mul hy)).mp (right_ne_zero_of_mul hy)

theorem all_repairs {n d : ℕ} {F : (Fin n → 𝔽) → U} (hf : Deg d F) (a : ℕ)
    (hd : vol (Fin n → 𝔽) ≤ (2:ℝ)^a * mass (fun x => F x = 0)) :
    Repairs (fun x => F x = 0) (coeff d * ((a:ℝ) + 1)) := by
  obtain ⟨p,hp,⟨x,_,hx⟩,hs⟩ := all_cert hf _ a (fun _ h => h) hd
  obtain ⟨I,hI,hfix⟩ := repairs_of_deg hp ⟨x,hx⟩
  refine ⟨I,hI.trans (by exact_mod_cast budget_bound d a),fun z => ?_⟩
  obtain ⟨y,hy,he⟩ := hfix z
  exact ⟨y,hs _ hy,he⟩

#print axioms all_cert
#print axioms budget_bound
#print axioms all_repairs
end
end Repair
