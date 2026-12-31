module

public import SeedPrinted

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {w k : ℕ} {d : ℝ}

/-- The ordinary, zero-one error convention of the external DNF theorem. -/
def Hard (F : J → Finset (I × Bool)) (d : ℝ) :=
  ∀ (D : ℕ) (p : Cube I → ℝ), Deg (ordinary I).coord D p →
    (∀ x, |p x - (if ∃ j, ∀ t ∈ F j, x t.1 = t.2 then 1 else 0)| ≤
      1/2 - 1/(Fintype.card I:ℝ)^2) → d ≤ D

lemma scale_bound {M n : ℕ} (h : M ≤ n^k) : levels M ≤ 1+Nat.clog 2 n*k := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _))

lemma inverse_square {M n : ℕ} (hm : 0 < M) (h : M ≤ n^k) (hn : 288*(k+1) ≤ n) :
    (1:ℝ)/n^2 ≤ 1/(288*levels M) := by
  have s : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self : n < 2^n).le
  have b : levels M ≤ 1+n*k := (scale_bound h).trans (Nat.add_le_add_left (Nat.mul_le_mul_right k s) _)
  have e : 288*levels M ≤ n^2 := by
    have h₀ : 1 ≤ n := by omega
    nlinarith only [Nat.mul_le_mul_right n hn,b,h₀]
  have hp : (0:ℝ) < levels M := Nat.cast_pos.mpr (levels_pos hm)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast e)

lemma Hard.price {F : J → Finset (I × Bool)} (hard : Hard F d) (hj : 0 < Fintype.card J)
    (many : Fintype.card J ≤ Fintype.card I ^ k) (large : 288*(k+1) ≤ Fintype.card I)
    (wide : 2*(w:ℝ) ≤ d) {D : ℕ} {p : Cube I → ℝ} (deg : Deg (ordinary I).coord (w+2*D) p)
    (err : ∀ x, |p x - (if ∃ j, ∀ t ∈ F j, x t.1 = t.2 then 1 else 0)| ≤
      1/2 - 1/(288*levels (Fintype.card J))) : d/4 ≤ D := by
  have q := hard _ p deg (fun x => (err x).trans (sub_le_sub_left (inverse_square hj many large) _))
  push_cast at q
  linarith

/-- The two lower bounds from a single external DNF lower bound. Both
    hold with the same constant and no loss in the power of n. -/
theorem both (F : J → Finset (I × Bool)) (hj : 0 < Fintype.card J)
    (hw : ∀ i, (F i).card ≤ w) (many : Fintype.card J ≤ Fintype.card I ^ k)
    (large : 288*(k+1) ≤ Fintype.card I) (wide : 2*(w:ℝ) ≤ d) (hard : Hard F d) :
    let m := levels (Fintype.card J)
    (∃ s σ, d/4 ≤ (bdeg (colored (live F) s σ):ℝ)) ∧ m ≤ 1+Nat.clog 2 (Fintype.card I)*k ∧
    ∃ (L : Type) (_ : Fintype L) (P : L → Finset ((I ⊕ Fin (4*m)) × Bool)) (c : Cube L),
      Fintype.card L ≤ (4*Fintype.card J)^4*Fintype.card J ∧ (∀ i, (P i).card ≤ w+4*m) ∧
      d/4 ≤ (bdeg (colored (live P) (fun _ => true) c):ℝ) := by
  intro m
  refine ⟨?_,scale_bound many,?_⟩
  · obtain ⟨p,deg,err⟩ := dnf_transfer F hj hw
    have low := hard.price hj many large wide deg err
    obtain ⟨z,_,top⟩ := exists_max_image univ
      (fun a : Cube J × Cube J => bdeg (colored (live F) a.1 a.2)) univ_nonempty
    refine ⟨z.1,z.2,low.trans (Nat.cast_le.mpr ?_)⟩
    exact Finset.sup_le top
  · obtain ⟨L,inst,P,c,count,width,p,deg,err⟩ := printed F hj hw
    exact ⟨L,inst,P,c,count,width,hard.price hj many large wide deg err⟩

end PartialComposition.Isolation.Seed
