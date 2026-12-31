module

public import UnboundedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.LegalProduct
open Round
open scoped Classical
variable {I J Ω : Type} {d : ℕ}

/-- Amplification is applied before extending off the legal domain. -/
lemma close_of_margin {B : Bits I Ω} {f : Promise Ω} {p : Ω → ℝ} (hp : Deg B.coord d p)
    (b : ∀ x, |p x| ≤ 1) (margin : ∀ x w, f x = some w → 1/4 ≤ sgn w * p x) :
    Close B f (1/3) (3^4*d) (fun x => iter 4 (p x)) := by
  refine ⟨iter_deg hp 4,fun x w h => ?_⟩
  have a := margin x w h
  have k := abs_le.mp (preserves (b x) 4)
  have j := abs_le.mp (b x)
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at a ⊢
  · have e := boost_four a (by linarith)
    rw [odd] at e
    rw [abs_le]
    constructor <;> linarith
  · have e := boost_four a j.2
    rw [abs_le]
    constructor <;> linarith

lemma shrink {a : ℝ} {w : Bool} (h : |a - sgn w| ≤ 1/3) :
    |3/4*a| ≤ 1 ∧ |3/4*a-sgn w| ≤ 1/2 ∧ 1/3 ≤ sgn w*(3/4*a) := by
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,abs_le] at h ⊢ <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith

variable [Fintype I] [Fintype J]

lemma total_bound {f : Promise (Cube I)} (total : ∀ z, ∃ w, f z = some w) :
    bdeg f ≤ udeg (ordinary I) f (1/3) := by
  obtain ⟨p,hp,good⟩ := udeg_spec (ordinary I) f (show (0:ℝ) ≤ 1/3 by norm_num)
  refine minimum ⟨hp.smul (3/4),fun z => ?_,fun z w h => (shrink (good z w h)).2.2⟩
  obtain ⟨w,h⟩ := total z
  exact (shrink (good z w h)).1

abbrev Alphabet (g : Promise (Cube J)) := {x : Cube J // (g x).isSome}

def code (g : Promise (Cube J)) : Bits J (Alphabet g) := ⟨Subtype.val,Subtype.val_injective⟩

def symbol (g : Promise (Cube J)) : Promise (Alphabet g) := fun a => g a.val

/-- Restricting the coordinate space, not extending the promise by dummy
    labels, keeps the margin constraint exactly on the legal inputs. -/
lemma alphabet_bound (g : Promise (Cube J)) :
    udeg (ordinary J) g (1/3) ≤ 3^4 * degree (code g) (symbol g) := by
  obtain ⟨p,hp,b,a⟩ := optimal (code g) (symbol g)
  have h := close_of_margin (B:=code g) (f:=symbol g) hp b
    (fun z w hz => le_trans (by norm_num) (a z w hz))
  obtain ⟨q,d,e⟩ := Deg.extend (x:=(ordinary J).coord) (v:=(Subtype.val : Alphabet g → Cube J)) h.1
  refine udeg_le ⟨d,fun x w hw => ?_⟩
  let z : Alphabet g := ⟨x,by simp [hw]⟩
  change |q z.val - sgn w| ≤ _
  rw [e]
  exact h.2 z w hw

end PartialComposition.Unbounded.LegalProduct
