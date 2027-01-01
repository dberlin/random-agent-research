module

public import PromiseSharpScale

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Suffix ParityReset Unbounded.PromiseCode
open scoped Classical
variable {G q : ℕ} {k : Fin G → ℕ}

def tail (q : ℕ) (r : Fin G) := univ.filter fun a : Signs G q => r.val ≤ level a.1

def need (k : Fin G → ℕ) (r : Fin G) := k r/500 + 1

/-- The same code serves the physical selector (prefix agreement and
coherence) and the lower bound (an aligned simultaneous suffix law). -/
structure Example (q : ℕ) (k : Fin G → ℕ) where
  frame : PrefixCode (dim q k) (Index q) (see (G:=G)) (fun _ => eps q)
  target : Target (dim q k)
  aligned : Aligned (outer frame.code (hidden target)) (dual frame.code (hidden target))
  order : ∀ r, Requires (dual frame.code (hidden target)) (tail q r) (need k r)

private abbrev classicalPayload {R : Type} [Fintype R] (m : R → ℕ) :
    Fintype (Payload m) := inferInstance

/-- Transport the uniform law before specializing R to Fin G: a generic
dependent product was enumerated using classical equality on R. -/
private theorem simultaneous_with {R I : Type} [Fintype R] [Fintype I] {m : R → ℕ}
    (ft : Fintype (Payload m)) {A : Matrix m I} {c : Payload m → Cube I} (h : Factors A c)
    (inj : Function.Injective c) (T : R → Finset I) (K : R → ℕ)
    (off : ∀ r i, i ∉ T r → A r i = ∅) (B : ℕ)
    (wires : Fintype.card I ≤ 2^(2*B)) (room : ∀ r, 2+2*B*K r < m r) :
    let _ : Fintype (Payload m) := ft
    ∃ b : Target m, Aligned (outer c (hidden b)) (dual c (hidden b)) ∧
      ∀ r, Requires (dual c (hidden b)) (T r) (K r + 1) := by
  have eq : ft = classicalPayload m := Subsingleton.elim _ _
  rw [eq]
  exact simultaneous h inj T K off B wires room

theorem example_exists (s : Scale q k) : Nonempty (Example q k) := by
  let _ : Nonempty (Index q) := ⟨⟨0,by positivity⟩⟩
  obtain ⟨P⟩ := prefix_exists (J:=Index q) (m:=dim q k) (T:=see (G:=G))
    (δ:=fun _ => eps q) (fun _ => by unfold eps; positivity) (fun _ => s.concentration)
  have inj : Function.Injective P.code := P.inject none all_seen s.eps_small
  have off (r : Fin G) (a : Signs G q) (no : a ∉ tail q r) : P.matrix r a = ∅ := by
    apply P.absent
    simp only [see,mem_filter,mem_univ,true_and]
    simpa only [tail,mem_filter,mem_univ,true_and] using no
  obtain ⟨b,h,o⟩ := simultaneous_with (m:=dim q k) inferInstance P.factors inj
    (tail q) (fun r => k r/500) off (51*q) s.wires s.space
  exact ⟨⟨P,b,h,o⟩⟩

namespace Example
variable (E : Example q k)

def seed := outer E.frame.code (hidden E.target)
def law := dual E.frame.code (hidden E.target)
def finalOuter (M : ℕ) := total M E.seed

lemma final_total (M : ℕ) (z) : ∃ b, E.finalOuter M z = some b := total_defined E.seed z

/-- One law works for every threshold on the same total outer. The last
class and the auxiliary class are both at level G−1. -/
theorem all_total (M : ℕ) :
    Aligned (E.finalOuter M) (repeated M E.law) ∧
    ∀ r : Fin G, Requires (repeated M E.law)
      (univ.filter fun a : Fin M × Signs G q => r.val ≤ level a.2.1) (M*need k r) := by
  refine ⟨E.aligned.replicate M,fun r => ?_⟩
  have e : (univ.filter fun a : Fin M × Signs G q => r.val ≤ level a.2.1) =
      (univ : Finset (Fin M)) ×ˢ tail q r := by ext; simp [tail]
  rw [e]
  exact (E.order r).replicate M

end Example
end PartialComposition.Sharp
