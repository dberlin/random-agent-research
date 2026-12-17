module
public import Bipartite
@[expose] public section
namespace MissingWord.Quantum
open Finset Matrix
open scoped Classical
noncomputable section

structure Register where
  basis : Type
  finite : Fintype basis

instance : CoeSort Register Type := ⟨Register.basis⟩
instance (U : Register) : Fintype U := U.finite

abbrev bit (U : Register) : Register := ⟨Bool × U,inferInstance⟩
abbrev Prob (X Z : Type) (U V : Register) := X → X → Amp U V → Z → ℝ

/-- Arbitrary input-controlled local isometries may introduce new work
registers. The message direction is fixed by the protocol, and a send
moves the indicated qubit, without measuring or copying it. Either party
can output from its local computational basis, including an abort. -/
inductive Runs (X Z : Type) : (U V : Register) → ℕ → Prob X Z U V → Prop where
  | alice {U V : Register} (g : X → U → Option Z) :
      Runs X Z U V 0 (fun x _ p => readout (g x) p)
  | bob {U V : Register} (g : X → V → Option Z) :
      Runs X Z U V 0 (fun _ y p => readout (g y) pᴴ)
  | gates {U V A B : Register} {c : ℕ} {P : Prob X Z A B}
      (L : X → Amp A U) (R : X → Amp B V) (l : ∀ x,Isometry (L x)) (r : ∀ y,Isometry (R y))
      (t : Runs X Z A B c P) : Runs X Z U V c (fun x y p => P x y (L x*p*(R y)ᴴ))
  | toBob {U V : Register} {c : ℕ} {P : Prob X Z U (bit V)}
      (t : Runs X Z U (bit V) c P) : Runs X Z (bit U) V (c+1) (fun x y p => P x y (send p))
  | toAlice {U V : Register} {c : ℕ} {P : Prob X Z (bit U) V}
      (t : Runs X Z (bit U) V c P) : Runs X Z U (bit V) (c+1) (fun x y p => P x y (back p))

variable {X Z : Type} {U V A B : Register} {c : ℕ} {P : Prob X Z U V}

theorem Runs.ok [Fintype Z] (run : Runs X Z U V c P) (x y : X) (p : Amp U V) :
    (∀ z,0≤P x y p z) ∧ ∑ z,P x y p z ≤ energy p := by
  induction run with
  | alice g => exact readout_ok (g x) p
  | bob g => exact ⟨(readout_ok (g y) pᴴ).1,(readout_ok (g y) pᴴ).2.trans_eq (turn p)⟩
  | gates L R l r _ ih =>
    have h := ih (L x*p*(R y)ᴴ); exact ⟨h.1,h.2.trans_eq (both (l x) (r y) p)⟩
  | toBob _ ih => exact ⟨(ih (send p)).1,(ih (send p)).2.trans_eq (sent p)⟩
  | toAlice _ ih => exact ⟨(ih (back p)).1,(ih (back p)).2.trans_eq (returned p)⟩

/-- A single answer probability as a sum of products of local operators. -/
def Separated (P : Prob X Z U V) (z : Z) (c : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (L : I → X → Amp U U) (R : I → X → Amp V V),
    Fintype.card I = 4^c ∧ (∀ i x,Contract (L i x)) ∧ (∀ i y,Contract (R i y)) ∧
    ∀ x y p,P x y p z = ∑ i,dot (L i x*p) (p*R i y)

theorem across {F : Prob X Z A B} (z : Z) (h : Separated F z c)
    (M : Bool → Amp A U) (N : Bool → Amp V B) (a : ∀ i,Contract (M i)) (b : ∀ i,Contract (N i)) :
    Separated (U:=U) (V:=V) (fun x y p => F x y (∑ i,M i*p*N i)) z (c+1) := by
  obtain ⟨I,inst,L,R,e,l,r,f⟩ := h
  refine ⟨I × Bool × Bool,inferInstance,fun i x => (M i.2.2)ᴴ*L i.1 x*M i.2.1,
    fun i y => N i.2.2*R i.1 y*(N i.2.1)ᴴ,?_,?_,?_,?_⟩
  · simp [Fintype.card_prod,e,pow_succ]
  · exact fun i x => Contract.compose (Contract.compose (Contract.adj (a _)) (l _ x)) (a _)
  · exact fun i y => Contract.compose (Contract.compose (b _) (r _ y)) (Contract.adj (b _))
  · intro x y p; simp only [f,Fintype.sum_prod_type,pull_sum]

theorem Runs.separated (run : Runs X Z U V c P) (z : Z) : Separated P z c := by
  induction run with
  | @alice U V g =>
    refine ⟨Unit,inferInstance,fun _ x => mask (g x) z,fun _ _ => 1,by simp,
      fun _ _ => mask_bound _ _,fun _ _ => Contract.unit _,?_⟩
    intro x y p; simp [as_dot]
  | @bob U V g =>
    refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ y => (mask (g y) z)ᴴ,by simp,
      fun _ _ => Contract.unit _,fun _ _ => Contract.adj (mask_bound _ _),?_⟩
    intro x y p; simp only [Fintype.sum_unique,Matrix.one_mul,as_dot]
    rw [← dual,conjTranspose_mul,conjTranspose_conjTranspose]
  | gates L R l r _ ih =>
    obtain ⟨I,inst,T,S,e,t,s,h⟩ := ih
    refine ⟨I,inst,fun i x => (L x)ᴴ*T i x*L x,fun i y => (R y)ᴴ*S i y*((R y)ᴴ)ᴴ,e,?_,?_,?_⟩
    · exact fun i x => Contract.compose (Contract.compose (Contract.adj (l x).bound) (t i x)) (l x).bound
    · exact fun i y => Contract.compose (Contract.compose (Contract.adj (r y).bound) (s i y))
        (Contract.adj (Contract.adj (r y).bound))
    · intro x y p; dsimp only; rw [h]; exact sum_congr rfl fun _ _ => pull ..
  | @toBob U V c F _ ih =>
    have h := across (U:=bit U) (V:=V) z ih (slice U) (slice V) (fun _ => slice_bound _) (fun _ => slice_bound _)
    simp only [send_sum]; exact h
  | @toAlice U V c F _ ih =>
    have h := across (U:=U) (V:=bit V) z ih (fun i => (slice U i)ᴴ) (fun i => (slice V i)ᴴ)
      (fun _ => Contract.adj (slice_bound _)) (fun _ => Contract.adj (slice_bound _))
    simp only [back_sum]; exact h

/-- A mixed prior is an arbitrary finite ensemble of subnormalized pure
vectors. The branch index is not given to the protocol. -/
structure Prior (U V : Register) where
  index : Type
  finite : Fintype index
  state : index → Amp U V
  norm : ∑ j,energy (state j)=1

instance (p : Prior U V) : Fintype p.index := p.finite

def answer (P : Prob X Z U V) (p : Prior U V) (z : Z) (x y : X) := ∑ j,P x y (p.state j) z

def part (v : ℂ) (b : Bool) := if b then v.re else v.im

theorem Runs.cost (run : Runs X Z U V c P) (p : Prior U V) (z : Z) :
    Xor.factor (answer P p z) (4^c) := by
  obtain ⟨I,inst,L,R,e,l,r,h⟩ := run.separated z
  let J := I × p.index × U × V × Bool
  let coordinates (f : I → p.index → Amp U V) (j : J) := part (f j.1 j.2.1 j.2.2.1 j.2.2.2.1) j.2.2.2.2
  have val (f g : I → p.index → Amp U V) : ∑ j,coordinates f j*coordinates g j =
      ∑ i,∑ k,dot (f i k) (g i k) := by
    simp only [J,Fintype.sum_prod_type,Fintype.sum_bool,coordinates,part,ite_true,Bool.false_eq_true,ite_false,expand]
  have bound (f : I → p.index → Amp U V) (ok : ∀ i k,energy (f i k) ≤ energy (p.state k)) :
      ∑ j,(coordinates f j)^2 ≤ 4^c := by
    simp only [sq,val]
    apply (sum_le_sum fun i _ => (sum_le_sum (fun k _ => ok i k)).trans_eq p.norm).trans
    rw [sum_const,card_univ,e,nsmul_eq_mul,mul_one]; push_cast; exact le_rfl
  refine ⟨J,inferInstance,fun x => coordinates (fun i k => L i x*p.state k),
    fun y => coordinates (fun i k => p.state k*R i y),?_,fun x => bound _ fun i k => l i x (p.state k),
    fun y => bound _ fun i k => Contract.right (r i y) (p.state k)⟩
  intro x y
  exact (sum_congr rfl fun k _ => h x y (p.state k)).trans (sum_comm.trans (val _ _).symm)

theorem Runs.answers [Fintype Z] (run : Runs X Z U V c P) (p : Prior U V) :
    (∀ z x y,0≤answer P p z x y) ∧ (∀ x y,∑ z,answer P p z x y ≤ 1) := by
  constructor
  · exact fun z x y => sum_nonneg fun i _ => (run.ok x y (p.state i)).1 z
  · intro x y; unfold answer; rw [sum_comm]
    exact (sum_le_sum fun i _ => (run.ok x y (p.state i)).2).trans_eq p.norm

open MissingWord.Xor

theorem entangled_lower {s : ℝ} (l : 1/2<s) (u : s≤1) :
    ∃ b : ℝ,0<b ∧ ∃ n₀ : ℕ,∀ n≥n₀,∀ (U V : Register) (p : Prior U V) (c : ℕ)
      (P : Prob (Rows (2^n) (n+1)) (Word (n+1)) U V),Runs _ _ U V c P →
      (∀ x y,s ≤ ∑ z ∈ valid x y,answer P p z x y) → b * Real.sqrt (2^n) ≤ c := by
  obtain ⟨a,g,n₀,h⟩ := answer_hardness l u
  have p : 0<Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨a/Real.log 4,by positivity,n₀,fun n hn U V ψ c P run good => ?_⟩
  have v := run.answers ψ
  have t := h n hn (4^c) (by positivity) ⟨answer P ψ,v.1,v.2,good,run.cost ψ⟩
  rw [Real.log_pow] at t
  rw [div_mul_eq_mul_div,div_le_iff₀ p]; exact t

#print axioms Runs.ok
#print axioms Runs.separated
#print axioms Runs.cost
#print axioms entangled_lower
end
end MissingWord.Quantum
