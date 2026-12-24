module

public import Survival
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace MonoidRestrictions.RankScale
open Finset Separators

variable {I P D M : Type} {R t J : ℕ}

def InBand (R j a : ℕ) : Prop := R^j < a ∧ a ≤ R^(j+1)

theorem band_unique (hr : 0 < R) {a j k : ℕ} (x : InBand R j a) (y : InBand R k a) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim (y.1.not_ge (x.2.trans (Nat.pow_le_pow_right hr h)))
  · exact h
  · exact False.elim (x.1.not_ge (y.2.trans (Nat.pow_le_pow_right hr h)))

variable [Fintype I]

open scoped Classical in
noncomputable def gaps (R : ℕ) (dist : I → Finset ℕ) (j : ℕ) : Finset I :=
  univ.filter fun i => ∃ a ∈ dist i, InBand R j a

/-- Equal gaps can be stored once. The open lower and closed upper
endpoints ensure that a power of R is charged to just one scale. -/
theorem gap_price (J : ℕ) (hr : 0 < R) (dist : I → Finset ℕ) (light : ∀ i, (dist i).card ≤ t) :
    (∑ j ∈ range J, (gaps R dist j).card) ≤ t * Fintype.card I := by
  classical
  have one (i : I) : ((range J).filter fun j => i ∈ gaps R dist j).card ≤ t := by
    let s := (range J).filter fun j => i ∈ gaps R dist j
    have ex (j : ↥s) : ∃ a ∈ dist i, InBand R j.val a :=
      (mem_filter.mp (show i ∈ gaps R dist j.val from (mem_filter.mp j.property).2)).2
    choose f mem hit using ex
    have inj : Function.Injective (fun j : ↥s => (⟨f j,mem j⟩ : ↥(dist i))) := by
      intro j k eq
      have e : f j = f k := congrArg Subtype.val eq
      exact Subtype.ext (band_unique hr (hit j) (e.symm ▸ hit k))
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe,Fintype.card_coe] at le
    exact le.trans (light i)
  calc
    _ = ∑ j ∈ range J, ∑ i : I, if i ∈ gaps R dist j then 1 else 0 :=
      sum_congr rfl fun _ _ => card_eq_sum_ite (subset_univ _)
    _ = ∑ i : I, ((range J).filter fun j => i ∈ gaps R dist j).card := by
      rw [sum_comm]; simp
    _ ≤ ∑ _ : I, t := sum_le_sum fun i _ => one i
    _ = _ := by simp [mul_comm]

variable [Fintype D] [DecidableEq I]

def edges (owner : P → I) (digit : P ≃ Fin R × D) (a b : Fin R) : Finset I :=
  (univ.image fun d => owner (digit.symm (a,d))) ∪ (univ.image fun d => owner (digit.symm (b,d)))

variable [Fintype P]

omit [Fintype I] in
theorem edge_price (hr : 32*t ≤ R) (owner : P → I) (digit : P ≃ Fin R × D) (a b : Fin R) :
    16*t*(edges owner digit a b).card ≤ Fintype.card P := by
  have le : (edges owner digit a b).card ≤ Fintype.card D + Fintype.card D :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_univ.le))
      (card_image_le.trans (card_univ.le)))
  rw [Fintype.card_congr digit,Fintype.card_prod,Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ le).trans ?_
  exact (show 16*t*(Fintype.card D + Fintype.card D) = 32*t*Fintype.card D by ring).le.trans
    (Nat.mul_le_mul_right _ hr)

variable [Monoid M] [DecidableEq M] [Fintype M] {B : (I → Bool) → ℕ → P → M}

theorem select (h : Nested B J) (scales : J = 64 * Fintype.card M * t) (ht : 0 < t)
    (hr : 32*t ≤ R) (owner : P → I) (digit : ℕ → P ≃ Fin R × D) (a b : Fin R)
    (l r : ℕ → Equiv.Perm P) (dist : I → Finset ℕ) (light : ∀ i, (dist i).card ≤ t)
    (pad : Fintype.card P ≤ 2*t*Fintype.card I) :
    ∃ j < J, ∃ (x : I → Bool) (S : Finset I), Fintype.card I ≤ 2 * S.card ∧
      (∀ i ∈ S, ∀ u ∈ dist i, u ≤ R^j ∨ R^(j+1) < u) ∧
      ∀ p, owner p ∈ S → (digit j p).1 ≠ a ∧ (digit j p).1 ≠ b ∧
        ∀ q, q = l j p ∨ q = r j p → ∀ y, y = x ∨ y = flip (owner p) x →
          rank (B y j q) = rank (B y (j+1) q) := by
  classical
  obtain ⟨j,hj,x,S,sz,avoid,good⟩ := survival h scales ht owner l r
    (fun j => edges owner (digit j) a b) (gaps R dist) pad
    (fun j _ => edge_price hr owner (digit j) a b) (gap_price J (by omega) dist light)
  refine ⟨j,hj,x,S,sz,?_,?_⟩
  · intro i hi u hu
    by_contra! bad
    exact (avoid i hi).2 (mem_filter.mpr ⟨mem_univ _,u,hu,bad⟩)
  · intro p hp
    have no := (avoid _ hp).1
    refine ⟨fun eq => no (mem_union_left _ ?_),fun eq => no (mem_union_right _ ?_),good p hp⟩
    · exact mem_image.mpr ⟨(digit j p).2,mem_univ _,by rw [← eq,Prod.mk.eta,Equiv.symm_apply_apply]⟩
    · exact mem_image.mpr ⟨(digit j p).2,mem_univ _,by rw [← eq,Prod.mk.eta,Equiv.symm_apply_apply]⟩

end MonoidRestrictions.RankScale
