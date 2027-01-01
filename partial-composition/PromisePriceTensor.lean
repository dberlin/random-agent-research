module

public import PromisePriceLocal

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset Spectral BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} {J : I → Type} {w : I → ℕ} {D j q d B : ℕ}

/-- Decompose one physical polynomial at the next bin. In each summand
the degrees of the two factors are charged jointly, not separately. -/
inductive Split {X Y A C : Type} (x : A → X → ℝ) (y : C → Y → ℝ) :
    ℕ → (X → Y → ℝ) → Prop where
  | term {a b d u v} : Deg x a u → Deg y b v → a+b ≤ d →
      Split x y d (fun z t => u z * v t)
  | add {d p l} : Split x y d p → Split x y d l → Split x y d (fun z t => p z t + l z t)

namespace Split
variable {X Y A C : Type} {x : A → X → ℝ} {y : C → Y → ℝ}
    {a b : ℕ} {p l : X → Y → ℝ}

lemma mono (h : Split x y a p) (e : a ≤ b) : Split x y b p := by
  induction h with
  | term u v a => exact .term u v (a.trans e)
  | add _ _ f g => exact .add (f e) (g e)

lemma mul (h : Split x y a p) (e : Split x y b l) :
    Split x y (a+b) (fun z t => p z t * l z t) := by
  induction h with
  | add _ _ f g => simp only [add_mul]; exact .add f g
  | @term a₁ a₂ a₀ u v f g c =>
    induction e with
    | add _ _ h k => simp only [mul_add]; exact .add h k
    | @term b₁ b₂ b₀ U V F G C =>
      convert Split.term (f.mul F) (g.mul G) (show a₁+b₁+(a₂+b₂) ≤ a₀+b₀ by omega) using 1
      funext z t
      ring
end Split

lemma split_plug {p : Blocks J → ℝ} (h : Deg (blocks J).coord d p) :
    Split (blocks J).coord (blocks (Group J D w j)).coord d (fun x y => p (plug x y)) := by
  induction h with
  | const c =>
    simpa only [mul_one] using (Split.term (Deg.const c) (Deg.const 1) (le_refl (0:ℕ)) :
      Split (blocks J).coord (blocks (Group J D w j)).coord 0 (fun _ _ => c*1))
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact a.mul b
  | mono _ e a => exact a.mono e
  | var s =>
    by_cases h : bucket D (w s.1) = j
    · convert Split.term (Deg.const (x:=(blocks J).coord) 1)
        (Deg.var (x:=(blocks (Group J D w j)).coord) ⟨⟨s.1,h⟩,s.2⟩) (le_refl 1) using 1
      funext x y
      simp only [Bits.coord,blocks,bit,plug,dite_eq_left h,one_mul]
    · convert Split.term (Deg.var (x:=(blocks J).coord) s)
        (Deg.const (x:=(blocks (Group J D w j)).coord) 1) (le_refl 1) using 1
      funext x y
      simp only [Bits.coord,blocks,bit,plug,dite_eq_right h,mul_one]

/-- A single currency for already extracted signs and still physical
variables. The numerator `q^2` keeps all accounting integral. -/
inductive Mix (w : I → ℕ) (J : I → Type) (q D B : ℕ) :
    (Cube I → Blocks J → ℝ) → Prop where
  | term {k d a p} : Budget w bit k a → Deg (blocks J).coord d p → d ≤ D →
      q^2*k + rate q*d ≤ B → Mix w J q D B (fun z x => a z * p x)
  | add {p l} : Mix w J q D B p → Mix w J q D B l → Mix w J q D B (fun z x => p z x + l z x)

lemma Mix.raw {p} (h : Mix w J q D B p) (z : Cube I) : Deg (blocks J).coord D (p z) := by
  induction h with
  | term a b c _ => exact (b.mono c).smul _
  | add _ _ f g => exact f.add g

lemma Mix.finish (hq : 0 < q) {p} (h : Mix w J q D B p) (x : Blocks J) :
    Budget w bit (B/q^2) (fun z => p z x) := by
  induction h with
  | @term k d a p u _ _ c =>
    have e : k ≤ B/q^2 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [Nat.mul_comm]; omega)
    simpa only [mul_comm (p x)] using (u.mono e).smul (p x)
  | add _ _ f g => exact f.add g

variable [Fintype I] [∀ i, Fintype (J i)]

def process (K : Kernel (Group J D w j)) (p : Cube I → Blocks J → ℝ) (z : Cube I) (x : Blocks J) :=
  act K (fun y => p z (plug x y)) (restrictSigns z)

lemma process_term {K : Kernel (Group J D w j)} (ok : Efficient q D j w K)
    {k : ℕ} {a : Cube I → ℝ} (h : Budget w bit k a)
    {p : Blocks J → Blocks (Group J D w j) → ℝ}
    (s : Split (blocks J).coord (blocks (Group J D w j)).coord d p)
    (le : d ≤ D) (cap : q^2*k + rate q*d ≤ B) :
    Mix w J q D (B+extra q D w j) (fun z x => act K (fun y => a z * p x y) (restrictSigns z)) := by
  induction s with
  | add _ _ f g =>
    simp only [act,mul_add,sum_add_distrib]
    exact .add (f le cap) (g le cap)
  | @term m n d u v f g joint =>
    obtain ⟨l,b,c⟩ := ok n (by omega) v g
    have charge : q^2*(k+l) + rate q*m ≤ B + extra q D w j := by
      have a := Nat.mul_le_mul_left (rate q) joint
      rw [Nat.mul_add] at a ⊢
      omega
    convert Mix.term (h.mul b) f (show m ≤ D by omega) charge using 1
    funext z x
    unfold act
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun y _ => by ring

lemma Mix.advance {K : Kernel (Group J D w j)} (ok : Efficient q D j w K)
    {p} (h : Mix w J q D B p) : Mix w J q D (B+extra q D w j) (process K p) := by
  induction h with
  | term a b c e => exact process_term ok a (split_plug b) c e
  | add _ _ f g =>
    convert Mix.add f g using 1
    funext z x
    simp only [process,act,mul_add,sum_add_distrib]

end PartialComposition.PriceDensity
