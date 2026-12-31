module

public import LiftFiber

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset
open scoped Classical
variable {I B : Type}

lemma project (a : I → B) (s : Finset I) : (select a s).image Prod.fst = s := by
  ext i
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact hj
  · intro hi
    exact mem_image.mpr ⟨(i,a i),mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩

lemma same {a b : I → B} {s : Finset I} (e : select a s = select b s) {i : I} (hi : i ∈ s) :
    a i = b i := by
  have h : (i,a i) ∈ select b s := e ▸ (show (i,a i) ∈ select a s from mem_map.mpr ⟨i,hi,rfl⟩)
  obtain ⟨j,_,h⟩ := mem_map.mp h
  change (j,b j) = (i,a i) at h
  exact (congrArg Prod.snd h).symm.trans (congrArg b (congrArg Prod.fst h))

variable [Fintype B]

/-- Once Alice's support is fixed, the address bits on its projection
    are prescribed. Overwrite them by arbitrary digits, injectively. -/
lemma multiplicity [Fintype I] (s : Finset I) (t : Finset (I × B)) :
    (Fintype.card B)^s.card * (univ.filter fun a : I → B => select a s = t).card ≤
      Fintype.card (I → B) := by
  let A := univ.filter fun a : I → B => select a s = t
  let put (p : (s → B) × ↥A) (i : I) := if h : i ∈ s then p.1 ⟨i,h⟩ else p.2.val i
  have inj : Function.Injective put := by
    intro p q h
    have eq := (mem_filter.mp p.2.property).2.trans (mem_filter.mp q.2.property).2.symm
    apply Prod.ext
    · funext i
      simpa only [put,dite_eq_left i.property] using congrFun h i.val
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · exact same eq hi
      · simpa only [put,dite_eq_right hi] using congrFun h i
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,A] using
    Fintype.card_le_of_injective put inj

variable [Fintype I]

def high (I : Type) [Fintype I] (r : ℕ) := univ.filter fun s : Finset I => r ≤ s.card

lemma tally (k : 0 < Fintype.card B) (r : ℕ) (t : Finset (I × B)) :
    (Fintype.card B:ℝ)^r * (∑ a : I → B, ∑ s ∈ high I r, if select a s = t then (1:ℝ) else 0) ≤
      Fintype.card (I → B) := by
  rw [sum_comm]
  by_cases ht : t.image Prod.fst ∈ high I r
  · rw [sum_eq_single_of_mem _ ht]
    · rw [sum_boole]
      exact_mod_cast (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right k (mem_filter.mp ht).2)).trans
        (multiplicity (t.image Prod.fst) t)
    · intro s _ h
      exact sum_eq_zero fun a _ => ite_eq_right fun e => h ((project a s).symm.trans
        (congrArg (fun u => u.image Prod.fst) e))
  · have e (s) (hs : s ∈ high I r) : ∀ a : I → B, select a s ≠ t := by
      intro a he
      apply ht
      rwa [← he,project]
    rw [sum_eq_zero (fun s hs => sum_eq_zero (fun a _ => ite_eq_right (e s hs a))),mul_zero]
    positivity

lemma packing (k : 0 < Fintype.card B) (r : ℕ) (p : Finset (I × B) → ℝ) (hp : ∀ t, 0 ≤ p t) :
    (Fintype.card B:ℝ)^r * (∑ a : I → B, ∑ s ∈ high I r, p (select a s)) ≤
      Fintype.card (I → B) * ∑ t, p t := by
  have count (a : I → B) (s : Finset I) : p (select a s) =
      ∑ t, (if select a s = t then (1:ℝ) else 0) * p t := by simp
  simp_rw [count]
  conv_lhs =>
    arg 2
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun t _ => ?_
  simp_rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tally k r t) (hp t)

end PartialComposition.Pattern
