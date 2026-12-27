import SenderChronology

namespace DepthThree.Sender
open Finset Nested Pretest Placement Classical
noncomputable section

namespace Output
variable {V X : Type*} {S : V → Type*} {W m : ℕ}

namespace Modular
variable (C : Modular V W m S) [∀ v, CommMonoid (S v)]

/-- Use the same penultimate pretests as the modular end, but test each
vote for nonzero *before* taking OR. For AND the nonzero votes mark
violations and `negate` complements their OR. The offset is a constant pin. -/
def triggered (z : ∀ v, S v) : Prop :=
  C.offset ≠ 0 ∨ ∃ e : C.taps, C.vote e (C.state z (C.src e)) ≠ 0

def boolOut (z : ∀ v, S v) := xor C.negate (decide (C.triggered z))

variable (T : X → X → ∀ v, S v)

def selected (x : X) : C.Coord → Prop
  | none => True
  | some ⟨e,r⟩ => C.left T (C.src e) x = r

lemma trigger_iff (one : OneSided T) (x y : X) :
    C.triggered (T x y) ↔ ∃ i, C.selected T x i ∧ C.column T y i ≠ 0 := by
  constructor
  · rintro (constant | ⟨e,hit⟩)
    · exact ⟨none,trivial,constant⟩
    · rw [C.split T one] at hit
      exact ⟨some ⟨e,_⟩,rfl,hit⟩
  · rintro ⟨(_ | ⟨e,r⟩),sel,hit⟩
    · exact .inl hit
    · change C.left T (C.src e) x = r at sel
      subst r
      refine .inr ⟨e,?_⟩
      rw [C.split T one]
      exact hit

/-- No rank argument is needed for a Boolean top: a witnessing coordinate
on the diagonal cannot be shared, since it would also fire off-diagonal. -/
theorem boolean_bound [Fintype X] [∀ v, Fintype (S v)]
    (small : ∀ v, Fintype.card (S v) ≤ m) (one : OneSided T)
    (diag : ∀ x y, C.triggered (T x y) ↔ x = y) :
    Fintype.card X ≤ 1 + m * W := by
  choose i hi using fun x => (C.trigger_iff T one x x).mp ((diag x x).mpr rfl)
  refine (Fintype.card_le_of_injective i ?_).trans (C.dimension small)
  intro x y eq
  exact (diag x y).mp ((C.trigger_iff T one x y).mpr
    ⟨i x,(hi x).1,by rw [eq]; exact (hi y).2⟩)

end Modular

/-- A symmetric end reads the last protected layer directly. Distinct
occurrences, including replicated or complemented pins, count separately. -/
structure Symmetric (V : Type*) (W : ℕ) (S : V → Type*) where
  src : Fin W → V
  taps : Finset (Fin W)
  vote : ∀ e, S (src e) → Bool
  accept : ℕ → Bool

namespace Symmetric
variable (C : Symmetric V W S)

def count (E : Finset (Fin W)) (z : ∀ v, S v) :=
  ∑ e ∈ E, (C.vote e (z (C.src e))).toNat

def out (z : ∀ v, S v) := C.accept (C.count C.taps z)

variable (T : X → X → ∀ v, S v)

def rowPins := C.taps.filter fun e => Row T (C.src e)

def rowCount (x : X) : Fin (W+1) :=
  ⟨C.count (C.rowPins T) (T x x),by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _e ∈ C.rowPins T, 1 := sum_le_sum fun _ _ => Bool.toNat_le _
      _ ≤ W := by simpa using card_le_univ (C.rowPins T)⟩

lemma split (one : OneSided T) (x y : X) :
    C.count C.taps (T x y) = (C.rowCount T x).val +
      C.count (C.taps.filter fun e => ¬Row T (C.src e)) (T y y) := by
  unfold rowCount rowPins count
  rw [← sum_filter_add_sum_filter_not C.taps (fun e => Row T (C.src e))]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro e he
    rw [(mem_filter.mp he).2 x y]
  · intro e he
    rw [((one _).resolve_left (mem_filter.mp he).2) x y]

/-- Even for an arbitrary final predicate, the row count distinguishes all
rows of equality and of its complement. -/
theorem bound [Fintype X] [DecidableEq X] (one : OneSided T) (polarity : Bool)
    (diag : ∀ x y, C.out (T x y) = xor polarity (decide (x = y))) :
    Fintype.card X ≤ W+1 := by
  have inj : Function.Injective (C.rowCount T) := by
    intro x y eq
    have same : C.out (T x y) = C.out (T y y) := by
      rw [out,out,C.split T one,C.split T one y y,eq]
    rw [diag,diag,Bool.xor_right_inj] at same
    simpa using same
  simpa using Fintype.card_le_of_injective _ inj

end Symmetric
end Output

namespace Chronology.Stack
open Output

variable {n W h b M l B ℓ k a m : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  {A : V → Type*} [∀ v, CommMonoid (A v)]
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}
  {U : Finset (Fin n)} {w : ℕ → ℕ} {R : Finset (Fin M)} {g : G}
  {pack : Packed U (fun i => pins G₀.src (site i)) w (script g k h w)}
  {frozen : P.Frozen pack h b l B R} (D : Stack frozen ℓ)

/-- Exactly the numerical and slot hypotheses of `funded_release`. -/
structure Ready (a : ℕ) : Prop where
  depth : 2 ≤ h
  size : leaves h w (h-1) 0 k = b
  fund : D.Funded (h-1) 0 k (2*k)
  outer_bill : (D.slots (.single 0)).card ≤ k / 4096
  large : 8192 ≤ k
  few : 4*(2*(h-1)+1) ≤ k
  positive : 0 < a
  space : 16*a^2+2 ≤ (k/32+1)/4+1

variable (ready : D.Ready a) (c : G) (hc : Five c) (f : G → Bool) (cross : f g ≠ f (g*c))
include ready hc cross

/-- Use the same released rows, programs and physical column witnesses for
all settings. Reindex the column by the shift to align its matching entry
with the diagonal. Flipping works for either direction of the crossing. -/
theorem funded_settings (out : (∀ v, A v) → Bool)
    (correct : ∀ z, out (D.eval z (h-1)) = f (List.ofFn z).prod) :
    ∃ T : Bits a → Bool → Bits a → Bits a → ∀ v, A v,
      ∀ u flip, OneSided (T u flip) ∧
        ∀ x y, out (T u flip x y) = xor (xor (f g) flip) (decide (x = y)) := by
  obtain ⟨r,p,col,val,split⟩ := D.funded_release ready.depth ready.size ready.fund
    ready.outer_bill ready.large ready.few ready.positive ready.space c hc
  let shift (u y : Bits a) : Bits a := fun j => xor (y j) (u j)
  let word (u : Bits a) (flip : Bool) (x y : Bits a) :=
    pack.raw (feed (r x) (p x (u,flip)) (col (shift u y)))
  refine ⟨fun u flip x y => D.eval (word u flip x y) (h-1),fun u flip => ⟨?_,?_⟩⟩
  · intro v
    rcases split (h-1) (Nat.sub_lt (by have := ready.depth; omega) (by decide)) v with row | column
    · exact .inl fun x y => row x (u,flip) (shift u y) (shift u x)
    · exact .inr fun x y => column (shift u y) x (u,flip) y (u,flip)
  · intro x y
    have aligned : Match x (shift u y) (u,flip) ↔ x = y := by
      simp [Match,shift,funext_iff]
    unfold word
    rw [correct,val,aligned]
    have inv : f (g*c) = !(f g) := by
      generalize f g = p, f (g*c) = q at cross ⊢
      cases p <;> cases q <;> first | rfl | exact (cross rfl).elim
    by_cases e : x = y <;> cases flip <;> simp [e,inv]

/-- Select the orientation for a top of the given polarity. -/
theorem funded_diagonal (out : (∀ v, A v) → Bool) (polarity : Bool)
    (correct : ∀ z, out (D.eval z (h-1)) = f (List.ofFn z).prod) :
    ∃ T : Bits a → Bits a → ∀ v, A v, OneSided T ∧
      ∀ x y, out (T x y) = xor polarity (decide (x = y)) := by
  obtain ⟨T,ok⟩ := D.funded_settings ready c hc f cross out correct
  obtain ⟨one,diag⟩ := ok (fun _ => false) (xor (f g) polarity)
  exact ⟨_,one,by simpa only [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] using diag⟩

theorem funded_modular [∀ v, Fintype (A v)] (C : Modular V W m A)
    (hm : 2 ≤ m) (small : ∀ v, Fintype.card (A v) ≤ m)
    (correct : ∀ z, C.out (D.eval z (h-1)) = f (List.ofFn z).prod) :
    2 ^ (2 ^ a) ≤ m ^ (1 + m * W) ∧
      (2 : ℝ)^a ≤ (1 + (m : ℝ) * W) * Real.logb 2 m := by
  obtain ⟨T,one,diag⟩ := D.funded_diagonal ready c hc f cross C.out C.negate correct
  have test (x y) : C.score (T x y) ≠ 0 ↔ x = y := by
    have e := diag x y
    rw [Modular.out,Bool.xor_right_inj] at e
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp e
  have cap : 2 ^ (2 ^ a) ≤ m ^ (1 + m * W) := by
    simpa [Bits] using C.binary_bound T hm small one test
  exact ⟨cap,by simpa using log_bound cap⟩

theorem funded_boolean [∀ v, Fintype (A v)] (C : Modular V W m A)
    (small : ∀ v, Fintype.card (A v) ≤ m)
    (correct : ∀ z, C.boolOut (D.eval z (h-1)) = f (List.ofFn z).prod) :
    2 ^ a ≤ 1 + m * W := by
  obtain ⟨T,one,diag⟩ := D.funded_diagonal ready c hc f cross C.boolOut C.negate correct
  have test (x y) : C.triggered (T x y) ↔ x = y := by
    have e := diag x y
    rw [Modular.boolOut,Bool.xor_right_inj] at e
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp e
  simpa [Bits] using C.boolean_bound T small one test

theorem funded_symmetric (C : Symmetric V W A)
    (correct : ∀ z, C.out (D.eval z (h-1)) = f (List.ofFn z).prod) :
    2 ^ a ≤ W+1 := by
  obtain ⟨T,one,diag⟩ := D.funded_diagonal ready c hc f cross C.out false correct
  simpa [Bits] using C.bound T one false diag

#check Output.Modular.boolean_bound
#print axioms Output.Modular.boolean_bound
#check Output.Symmetric.bound
#print axioms Output.Symmetric.bound
#check funded_settings
#print axioms funded_settings
#check funded_diagonal
#print axioms funded_diagonal
#check funded_modular
#print axioms funded_modular
#check funded_boolean
#print axioms funded_boolean
#check funded_symmetric
#print axioms funded_symmetric

end Chronology.Stack
end
end DepthThree.Sender
