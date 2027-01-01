module

public import PromiseQuotientTensor
public import PromiseQuotientDiscount

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction PriceDensity
open scoped Classical
variable {I : Type} [Fintype I] {D j : ℕ} {w u : I → ℕ} {K : Finset (Finset I)}

/-- Restrict the subgroup to local patterns; the definition is by equality
on the whole sign cube, not merely equality on a witness support. -/
def localGroup (K : Finset (Finset I)) (D : ℕ) (w : I → ℕ) (j : ℕ) :=
  (univ : Finset (Finset (Band D w j))).filter fun U =>
    ∃ Z ∈ K, ∀ z : Cube I, walsh U (restrictSigns z) = walsh Z z

lemma local_closed (c : Closed K) (D : ℕ) (w : I → ℕ) (j : ℕ) : Closed (localGroup K D w j) := by
  constructor
  · exact mem_filter.mpr ⟨mem_univ _,∅,c.zero,fun _ => by simp [walsh]⟩
  intro S T h g
  obtain ⟨A,a,p⟩ := (mem_filter.mp h).2
  obtain ⟨B,b,q⟩ := (mem_filter.mp g).2
  exact mem_filter.mpr ⟨mem_univ _,symmDiff A B,c.add a b,
    fun z => by rw [← walsh_mul,← walsh_mul,p z,q z]⟩

def embed (D : ℕ) (w : I → ℕ) (j : ℕ) : Band D w j ↪ I := ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype I] in
lemma local_price (v : ℕ) (cap : ∀ i : Band D w j, u i.val ≤ v) (T : Finset (Band D w j)) :
    ∃ A : Finset I, (∑ i ∈ A, u i) ≤ v*T.card ∧
      ∀ z : Cube I, walsh T (restrictSigns z) = walsh A z := by
  refine ⟨T.map (embed D w j),?_,?_⟩
  · rw [sum_map]
    change (∑ i ∈ T, u i.val) ≤ v * T.card
    simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum (s:=T) (fun i _ => cap i)
  intro z
  rw [walsh,walsh,prod_map]
  rfl

lemma merge (c : Closed K) (S : Finset ℕ) (v : ℕ → ℕ) (T : Patterns D w) (l : ℕ → ℕ)
    (cap : ∀ j ∈ S, ∀ i : Band D w j, u i.val ≤ v j)
    (cost : ∀ j ∈ S, MinLength (localGroup K D w j) (T j) (l j)) :
    ∃ A Z, Z ∈ K ∧ (∑ i ∈ A, u i) ≤ (∑ j ∈ S, v j*l j) ∧
      ∀ z : Cube I, wave S T z = walsh (symmDiff A Z) z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,∅,c.zero,by simp,by simp [wave,walsh]⟩
  | @insert j S fresh ih =>
    obtain ⟨A,Z,hZ,p,h⟩ := ih (fun i hi => cap i (mem_insert_of_mem hi))
      (fun i hi => cost i (mem_insert_of_mem hi))
    obtain ⟨U,b,e⟩ := (cost j (mem_insert_self ..)).1
    obtain ⟨V,hV,a⟩ := (mem_filter.mp b).2
    obtain ⟨B,price,val⟩ := local_price _ (cap j (mem_insert_self ..)) U
    refine ⟨symmDiff B A,symmDiff V Z,c.add hV hZ,?_,?_⟩
    · rw [sum_insert fresh,← e]
      exact (cost_xor u B A).trans (Nat.add_le_add price p)
    intro z
    have eq : walsh (T j) (restrictSigns z) = walsh (symmDiff B V) z := by
      rw [← walsh_mul,← val,← a,← walsh_mul,← mul_assoc,← sq,walsh_sq,one_mul]
    rw [wave,prod_insert fresh,xor_shuffle,← walsh_mul,eq]
    exact congrArg (walsh (symmDiff B V) z * ·) (h z)

/-- A nonzero term selected after all bins have been processed produces
one global shift, so `discount_once` can be applied without summing A. -/
lemma merged_cost (c : Closed K) (S : Finset ℕ) (v : ℕ → ℕ) (T : Patterns D w) (l : ℕ → ℕ)
    (cap : ∀ j ∈ S, ∀ i : Band D w j, u i.val ≤ v j)
    (cost : ∀ j ∈ S, MinLength (localGroup K D w j) (T j) (l j))
    {φ : Cube I → ℝ} (hit : (∑ z, φ z * wave S T z) ≠ 0) :
    quotientCost K u φ ≤ ∑ j ∈ S, v j*l j := by
  obtain ⟨A,Z,hZ,p,h⟩ := merge c S v T l cap cost
  apply le_trans _ p
  apply Nat.sInf_le (s:={m : ℕ | ∃ S Z, Z ∈ K ∧ moment φ (symmDiff S Z) ≠ 0 ∧ (∑ i ∈ S, u i) = m})
  refine ⟨A,Z,hZ,?_,rfl⟩
  simp_rw [h] at hit
  exact hit

end PartialComposition.PriceQuotient
