module

public import PromisePriceTensor
public import PromiseQuotientControl

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction PriceDensity
open scoped Classical
variable {I : Type} {J : I → Type} {D L j d : ℕ} {w : I → ℕ} {S : Finset ℕ}

abbrev Patterns (D : ℕ) (w : I → ℕ) := ∀ j : ℕ, Finset (Band D w j)
abbrev Rule (D : ℕ) (w : I → ℕ) := ∀ j : ℕ, ℕ → Finset (Band D w j) → Prop

def wave (S : Finset ℕ) (T : Patterns D w) (z : Cube I) :=
  ∏ j ∈ S, walsh (T j) (restrictSigns z)

/-- Retain every local sign pattern, including its bin and physical charge.
No choice of a dual witness or of an active layer is made in the tensor step. -/
inductive Expansion (law : Rule D w) (J : I → Type) (L : ℕ) (S : Finset ℕ) :
    (Cube I → Blocks J → ℝ) → Prop where
  | zero : Expansion law J L S (fun _ _ => 0)
  | term {d p} (T : Patterns D w) (u : ℕ → ℕ) :
      (∀ j ∈ S, law j (u j) (T j)) → (∑ j ∈ S, u j) + d ≤ L → Deg (blocks J).coord d p →
      Expansion law J L S (fun z x => wave S T z * p x)
  | add {p a} : Expansion law J L S p → Expansion law J L S a →
      Expansion law J L S (fun z x => p z x + a z x)

variable {law : Rule D w}

lemma Expansion.raw {p} (h : Expansion law J L S p) (z : Cube I) : Deg (blocks J).coord L (p z) := by
  induction h with
  | zero => exact Deg.constant _
  | term _ _ _ n a => exact (a.mono (by omega)).smul _
  | add _ _ f g => exact f.add g

lemma Expansion.sum {A : Type} (U : Finset A) (p : A → Cube I → Blocks J → ℝ)
    (h : ∀ a ∈ U, Expansion law J L S (p a)) :
    Expansion law J L S (fun z x => ∑ a ∈ U, p a z x) := by
  induction U using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert a U fresh ih =>
    simp only [sum_insert fresh]
    exact .add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma add_pattern (fresh : j ∉ S) {T : Patterns D w} {u : ℕ → ℕ}
    (paid : ∀ i ∈ S, law i (u i) (T i)) {a b : ℕ} {p : Blocks J → ℝ}
    (total : (∑ i ∈ S, u i) + (a+b) ≤ L) (f : Deg (blocks J).coord a p)
    {U : Finset (Band D w j)} (legal : law j b U) (c : ℝ) :
    Expansion law J L (insert j S) (fun z x => wave S T z * p x * (c*walsh U (restrictSigns z))) := by
  let V := Function.update T j U
  let v := Function.update u j b
  have keep (i) (hi : i ∈ S) : i ≠ j := by rintro rfl; exact fresh hi
  have bill : (∑ i ∈ insert j S, v i) + a ≤ L := by
    have e : (∑ i ∈ S, v i) = ∑ i ∈ S, u i :=
      sum_congr rfl fun i hi => Function.update_of_ne (keep i hi) _ _
    rw [sum_insert fresh,e,show v j = b from Function.update_self ..]
    omega
  have safe : ∀ i ∈ insert j S, law i (v i) (V i) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|mem
    · simpa [V,v] using legal
    simpa only [V,v,Function.update_of_ne (keep i mem)] using paid i mem
  have join (z) : wave (insert j S) V z = walsh U (restrictSigns z) * wave S T z := by
    rw [wave,prod_insert fresh,show V j = U from Function.update_self ..,wave]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [show V i = T i from Function.update_of_ne (keep i hi) _ _]
  convert Expansion.term V v safe bill (f.smul c) using 1
  funext z x
  rw [join]
  ring

variable [Fintype I] [∀ i, Fintype (J i)]

def Supports (law : Rule D w) (L j : ℕ) (A : Kernel (Group J D w j)) :=
  ∀ d, d ≤ L → ∀ p, Deg (blocks (Group J D w j)).coord d p →
    ∀ T, walshCoeff (act A p) T ≠ 0 → law j d T

lemma process_split {A : Kernel (Group J D w j)} (h : Supports law L j A) (fresh : j ∉ S)
    {T : Patterns D w} {u : ℕ → ℕ} (paid : ∀ i ∈ S, law i (u i) (T i))
    {p : Blocks J → Blocks (Group J D w j) → ℝ}
    (split : Split (blocks J).coord (blocks (Group J D w j)).coord d p)
    (total : (∑ i ∈ S, u i) + d ≤ L) :
    Expansion law J L (insert j S)
      (fun z x => act A (fun y => wave S T z * p x y) (restrictSigns z)) := by
  induction split with
  | add _ _ a b =>
    simp only [act,mul_add,sum_add_distrib]
    exact .add (a total) (b total)
  | @term a b d f g m n joint =>
    have fee : (∑ i ∈ S, u i) + (a+b) ≤ L := by omega
    have lift (z : Cube I) (x : Blocks J) :
        act A (fun y => wave S T z * (f x * g y)) (restrictSigns z) =
          ∑ U, wave S T z * f x * (walshCoeff (act A g) U * walsh U (restrictSigns z)) := by
      rw [← mul_sum,← walsh_expansion]
      unfold act
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [lift]
    apply Expansion.sum _ (fun U z x => wave S T z * f x *
      (walshCoeff (act A g) U * walsh U (restrictSigns z)))
    intro U _
    by_cases e : walshCoeff (act A g) U = 0
    · simp only [e,zero_mul,mul_zero]; exact .zero
    exact add_pattern fresh paid fee m (h b (by omega) g n U e) _

lemma Expansion.advance {A : Kernel (Group J D w j)} (ok : Supports law L j A) (fresh : j ∉ S)
    {p} (h : Expansion law J L S p) : Expansion law J L (insert j S) (process A p) := by
  induction h with
  | zero =>
    convert Expansion.zero (law:=law) (J:=J) (L:=L) (S:=insert j S) using 1
    funext z x
    simp [process,act]
  | term _ _ paid total d => exact process_split ok fresh paid (split_plug d) total
  | add _ _ f g =>
    convert Expansion.add f g using 1
    funext z x
    simp only [process,act,mul_add,sum_add_distrib]

omit [∀ i, Fintype (J i)] in
lemma Expansion.contributes {p} (h : Expansion law J L S p) {φ : Cube I → ℝ} {x : Blocks J}
    (hit : (∑ z, φ z*p z x) ≠ 0) :
    ∃ T : Patterns D w, ∃ u : ℕ → ℕ, (∀ i ∈ S, law i (u i) (T i)) ∧
      (∑ i ∈ S, u i) ≤ L ∧ (∑ z, φ z * wave S T z) ≠ 0 := by
  induction h with
  | zero => simp at hit
  | term T u paid cap _ =>
    refine ⟨T,u,paid,by omega,?_⟩
    intro eq
    apply hit
    simp only [← mul_assoc,← sum_mul,eq,zero_mul]
  | @add p a _ _ f g =>
    simp only [mul_add,sum_add_distrib] at hit
    by_cases e : (∑ z, φ z*p z x) = 0
    · rw [e,zero_add] at hit; exact g hit
    exact f e

end PartialComposition.PriceQuotient
