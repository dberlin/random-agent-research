module

public import HardIndex
public import HardMatrix
public import HardTransducer

@[expose] public section
noncomputable section
namespace Multi.Hard
open Multi.TM SignedRepair

/-- One deterministic one-tape machine, at every input length, printing a
    single decision bit with a polynomial clock in 2^m. -/
def ETime (L : List Bool → Bool) : Prop :=
  ∃ (Q A : Type) (_ : Finite Q) (_ : Finite A) (M : OneTape Q A) (p : ℕ → ℕ),
    Poly p ∧ M.Deterministic ∧
    (∀ (c : OneTape.Cfg Q A) b, M.accept c.q = true → M.step c b = c) ∧
    ∀ x : List Bool, ∃ k ≤ p (2^x.length), ∃ d, M.Run (M.initial x) k d ∧
      M.accept d.q = true ∧ M.output (d.tape 0) = some (L x) ∧
      ∀ i : ℕ, M.output (d.tape (i+1)) = none

def envelope (x : List Bool) := 2^x.length

private theorem input_bound : Bound envelope List.length :=
  (Bound.input envelope).mono fun _ => Nat.lt_two_pow_self.le

/-- The sweep and one-tape compiler bounds are polynomials in actual term
    time plus input length, and therefore remain polynomials in 2^m. -/
theorem compile_E {L : List Bool → Bool} (term : C envelope (fun x => [x]) (fun x => [L x])) :
    ETime L := by
  obtain ⟨t,ht,bt,_⟩ := term
  obtain ⟨Q,A,hq,ha,S,p,hp,quiet,det,go⟩ := t.sweep
  obtain ⟨Q',A',hq',ha',M,r,hr,hd,halt,sim,_⟩ := S.toTM_exists quiet
  choose k hk using go
  choose q u finish using fun x => (hk x).2
  have first : Bound envelope k := ((bt.add input_bound).comp hp).mono fun x => (hk x).1
  obtain ⟨g,hg,bound⟩ := (input_bound.add first).comp hr
  refine ⟨Q',A',hq',ha',M,g,hg,hd det,halt,fun x => ?_⟩
  obtain ⟨run,yes,out⟩ := finish x
  obtain ⟨i,hi,d,reach,stop,mem⟩ := sim x _ _ _ run
  have printed (j : ℕ) : M.output (d.tape j) = [L x][j]? :=
    (mem j).trans ((out j).trans (by rw [ht]))
  exact ⟨i,hi.trans (bound x),d,reach,stop.trans yes,printed 0,fun j => by simpa using printed (j+1)⟩

/-- Only the length and the fixed integer L choose the graph. In particular
    this function receives neither the threshold nor a hard graph as advice. -/
def language (L : ℕ) (f : List Bool → List Bool) (x : List Bool) : Bool :=
  let j := x.length / L
  address x (f (adjacency j (oddWord j)))

theorem language_E (L : ℕ) {f : List Bool → List Bool} (printer : Prints f) :
    ETime (language L f) := by
  let Γ := fun x : List Bool => [x]
  have input : C envelope Γ id := C.pick 0 (fun _ => rfl) input_bound
  let j := fun x : List Bool => x.length / L
  have exp : U envelope Γ (fun x => j x + 2) :=
    (input.length.op (U.const L) .div).op (U.const 2) .add
  have payment : Bound envelope (fun x => 2^(j x + 2)) := by
    refine ((Bound.input envelope).mul (.const 4)).mono ?_
    intro x
    rw [pow_add]
    exact Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  have size : U envelope Γ (fun x => (dyadic (j x)).b) :=
    (power_word exp payment).congr fun x => (dyadic_bits _).symm
  have response := compose printer (matrix_word (j := j) size)
  exact compile_E (read_word input response (Bound.input envelope))

end Multi.Hard
