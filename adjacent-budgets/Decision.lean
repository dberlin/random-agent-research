module
public import Scan

@[expose] public section
namespace Adjacent.Decision
open Finset Filter Layout Protocol Product Adjacent.Uniform Hash Machine Portfolio External Adjacent.Runtime
set_option synthInstance.maxSize 512
variable {b c N s t p e : ℕ}

/-- A single fixed code and clock. A nonhalting computation, or one of
incorrect output length, is decoded as the empty support. -/
def selector (p e : ℕ) : Selector (clock e) := fun N z =>
  match Machine.output p N (List.ofFn z.1) (tapeOf z.2) (clock e N) with
  | none => ∅
  | some out => if out.length = N then univ.filter fun i => out[i.val]?.getD false else ∅

def rawBits (s : ℕ) := s*height s + s*height s + height s

def rawTape (s : ℕ) : Word (rawBits s) ≃ Raw s :=
  let mat : Word (s * height s) ≃ Matrix s := (castWord (Nat.mul_comm _ _)).trans (blocks _ _)
  (Hash.split _ _).trans (((Hash.split _ _).trans (mat.prodCongr mat)).prodCongr (Equiv.refl _))

def innerBits (s N c e : ℕ) := s^5*(2*N^c*s^6)*(s^6*header s+(N+clock e N))
def seedBits (s N c e : ℕ) := s*4*(rawBits s+innerBits s N c e)

def tapes (b c N e : ℕ) : Word (seedBits (index b N) N c e) ≃ TrialTape (clock e) b c N :=
  let s := index b N
  let batch : Word (s^6*header s+(N+clock e N)) ≃ Tape (Query s) (Samples (clock e) N) (s^6) :=
    (Hash.split _ _).trans ((blocks _ _).prodCongr (Hash.split _ _))
  let inner : Word (innerBits s N c e) ≃ Randomness (clock e) b N c :=
    (blocks _ _).trans (Equiv.piCongrRight fun _ => batch)
  (blocks _ _).trans (Equiv.piCongrRight fun _ =>
    (Hash.split _ _).trans ((rawTape s).prodCongr inner))

def run (b c N p e prog n : ℕ) (y : List Bool) (r : Word (seedBits (index b N) N c e)) :=
  Scan.decideAt (selector p e) b c N prog n y (tapes b c N e r)

def wrongAt (b c N p e prog n : ℕ) (f : Machine.Map)
    (z : Word (f.seed n) × Word (seedBits (index b N) N c e)) :=
  let y := List.ofFn (f.eval n z.1)
  ¬(run b c N p e prog n y z.2 = true ↔ YES (tag (index b N) y))

theorem reindex (f : Machine.Map) (prog n k : ℕ)
    (h : k*count (errorAt (selector p e) b c N prog f n) ≤
      Fintype.card (Word (f.seed n) × TrialTape (clock e) b c N)) :
    k*count (wrongAt b c N p e prog n f) ≤
      Fintype.card (Word (f.seed n) × Word (seedBits (index b N) N c e)) := by
  let E := (Equiv.refl (Word (f.seed n))).prodCongr (tapes b c N e)
  rw [Fintype.card_congr E]
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply change_tape E
  intro z hz
  simp only [wrongAt,run,Scan.decide_eq] at hz
  exact hz

/-- Per proposed answer: search through physical positions for an overwrite,
run the given code at the resulting input, then read back one bounded row.
Allow full reinsertion and a mask scan per requested bit of the answer. -/
def attemptWork (p e b N : ℕ) :=
  let s := index b N
  let machine := (N+clock e N+1)*(p+64)
  let install := (N+1)*(1+64*(s^6*header s))
  let readback := workCap b N + (N+1)*(N+1)
  (1+2*s)*(machine + install + readback) + verifyCap s

/-- Both scans of the first verified level/position are charged, even when
one is empty. The last two factors include the reported answer itself.
No evaluation of a predicate on all possible witnesses occurs. -/
def charges (s N c b p e : ℕ) :=
  let Q := s^6
  let T := s^5*(2*N^c*Q)
  let attempt := attemptWork p e b N
  let inner := (T+1)*(Q+1)*(attempt+1)
  let outer := (1+s*4)*(1+(height s+1))
  let build := (height s+1)*(64+s*64) + verifyCap s
  let verify := (s+1)*(bitCap s+64) + (8*s+1+(1+s*(5+s+s)))
  seedBits s N c e + lookupWork b N + outer*(build+verify+(2*s+1)*inner)+verify

theorem poly_sub {f g : ℕ → ℕ} (hg : PolyLength g) (h : ∀ n, f n ≤ g n) : PolyLength f := by
  obtain ⟨e,he⟩ := hg; exact ⟨e,fun n => (h n).trans (he n)⟩

theorem poly_comp {f g : ℕ → ℕ} (hf : PolyLength f) (hg : PolyLength g) :
    PolyLength (fun n => f (g n)) := by
  obtain ⟨e,h⟩ := hf
  exact poly_sub (poly_pow e (poly_add hg (poly_const 2))) fun n => h _

local infixl:65 " ⊕ₚ " => poly_add
local infixl:70 " ⊗ₚ " => poly_mul

variable {u v : ℕ → ℕ}

theorem poly_header (h : PolyLength u) : PolyLength (fun n => header (u n)) :=
  poly_const 2 ⊗ₚ poly_clog h ⊕ₚ poly_clog (poly_height h ⊕ₚ poly_const 1) ⊕ₚ
    poly_height h ⊗ₚ (poly_const 2 ⊗ₚ h ⊕ₚ poly_const 1)

theorem poly_stage (b d start : ℕ) : PolyLength (fun n => stage b d start n n) := by
  have h := poly_const start ⊕ₚ poly_const 2 ⊕ₚ poly_pow d poly_id ⊕ₚ poly_const 9600001 ⊗ₚ poly_id
  have m := poly_pow b h
  have body := poly_const 24 ⊗ₚ poly_pow 2 (m ⊕ₚ poly_const 1) ⊗ₚ poly_pow 7 h ⊕ₚ m
  simp only [stage,base,body_eq]
  exact poly_const 2 ⊗ₚ poly_pow 6 h ⊗ₚ poly_header h ⊕ₚ body

theorem poly_seed (hu : PolyLength u) (hv : PolyLength v) (c e : ℕ) :
    PolyLength (fun n => seedBits (u n) (v n) c e) := by
  have q := poly_pow 6 hu
  have T := poly_pow 5 hu ⊗ₚ (poly_const 2 ⊗ₚ poly_pow c hv ⊗ₚ q)
  have raw := hu ⊗ₚ poly_height hu ⊕ₚ hu ⊗ₚ poly_height hu ⊕ₚ poly_height hu
  have clk := poly_pow e (hv ⊕ₚ poly_const 2)
  exact hu ⊗ₚ poly_const 4 ⊗ₚ (raw ⊕ₚ T ⊗ₚ (q ⊗ₚ poly_header hu ⊕ₚ (hv ⊕ₚ clk)))

theorem poly_attempt (b p e : ℕ) : PolyLength (attemptWork p e b) := by
  have i := poly_id
  have s : PolyLength (index b) := poly_sub i (fun _ => Nat.findGreatest_le _)
  have one := poly_const 1
  have machine := (i ⊕ₚ poly_pow e (i ⊕ₚ poly_const 2) ⊕ₚ one) ⊗ₚ poly_const (p+64)
  have install := (i ⊕ₚ one) ⊗ₚ (one ⊕ₚ poly_const 64 ⊗ₚ (poly_pow 6 s ⊗ₚ poly_header s))
  have readback := work_poly b ⊕ₚ (i ⊕ₚ one) ⊗ₚ (i ⊕ₚ one)
  exact (one ⊕ₚ poly_const 2 ⊗ₚ s) ⊗ₚ (machine ⊕ₚ install ⊕ₚ readback) ⊕ₚ poly_comp policy_poly s

theorem poly_charges (hu : PolyLength u) (hv : PolyLength v) (b c p e : ℕ) :
    PolyLength (fun n => charges (u n) (v n) c b p e) := by
  have one := poly_const 1
  have two := poly_const 2
  have D := poly_const 64
  have q := poly_pow 6 hu
  have T := poly_pow 5 hu ⊗ₚ (two ⊗ₚ poly_pow c hv ⊗ₚ q)
  have inner := (T ⊕ₚ one) ⊗ₚ (q ⊕ₚ one) ⊗ₚ (poly_comp (poly_attempt b p e) hv ⊕ₚ one)
  have outer := (one ⊕ₚ hu ⊗ₚ poly_const 4) ⊗ₚ (one ⊕ₚ (poly_height hu ⊕ₚ one))
  have build := (poly_height hu ⊕ₚ one) ⊗ₚ (D ⊕ₚ hu ⊗ₚ D) ⊕ₚ poly_comp policy_poly hu
  have bit : PolyLength bitCap := poly_id ⊗ₚ (poly_id ⊕ₚ poly_const 3) ⊕ₚ poly_const 128 ⊗ₚ
    (one ⊕ₚ poly_clog poly_id ⊕ₚ poly_id ⊕ₚ two ⊗ₚ poly_id)
  have verify := (hu ⊕ₚ one) ⊗ₚ (poly_comp bit hu ⊕ₚ D) ⊕ₚ
    (poly_const 8 ⊗ₚ hu ⊕ₚ one ⊕ₚ (one ⊕ₚ hu ⊗ₚ (poly_const 5 ⊕ₚ hu ⊕ₚ hu)))
  have lookup : PolyLength (lookupWork b) := poly_sub (work_poly b)
    (fun n => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  exact poly_seed hu hv c e ⊕ₚ poly_comp lookup hv ⊕ₚ
    outer ⊗ₚ (build ⊕ₚ verify ⊕ₚ (two ⊗ₚ hu ⊕ₚ one) ⊗ₚ inner) ⊕ₚ verify

def lengthAt (b d start u : ℕ) := stage b d start u u

def cost (b c d start p e u : ℕ) :=
  let N := lengthAt b d start u
  let s := index b N
  charges s N c b p e + seedBits s N c e

theorem cost_poly (b c d start p e : ℕ) : PolyLength (cost b c d start p e) := by
  have hn : PolyLength (lengthAt b d start) := poly_stage b d start
  have hs := poly_comp (show PolyLength (index b) from
    poly_sub poly_id fun _ => Nat.findGreatest_le _) hn
  exact poly_charges hs hn b c p e ⊕ₚ poly_seed hs hn c e

def E₀ (b : ℕ) := ∃ p e, Noticeable .eventual
  (CertWin Compute.search Compute.inversion b 0 (selector p e))

/-- The selector, amplification exponent, represented sampler, padding and
clock are fixed before the external length n and inverse tolerance k.
`run` takes only the sampled data and a single independent fair word. -/
theorem sampled_decision (hb : 0 < b) (win : E₀ b) (f : Machine.Map) :
    ∃ p e c prog d start time, ∀ n ≥ 2, ∀ k : ℕ,
      let N := lengthAt b d start (n+k)
      let s := index b N
      f.length n < s ∧
      charges s N c b p e + seedBits s N c e ≤ clock time (n+k) ∧
      k * count (wrongAt b c N p e prog n f) ≤
        Fintype.card (Word (f.seed n) × Word (seedBits s N c e)) := by
  obtain ⟨p,e,hw⟩ := win
  obtain ⟨c,hc⟩ := selector_to_question Compute.policy .eventual hb 0 (selector p e) hw
  obtain ⟨start,hs⟩ := eventually_atTop.mp hc
  obtain ⟨prog,d,hr⟩ := universal_representation f
  obtain ⟨time,ht⟩ := cost_poly b c d start p e
  refine ⟨p,e,c,prog,d,start,time,fun n hn k => ?_⟩
  let N := lengthAt b d start (n+k)
  have hs' : index b N = start + 2 + (n+k)^d + 9600001*(n+k) := index_base hb _
  have high : start ≤ N := by
    have h : index b N ≤ N := Nat.findGreatest_le _
    omega
  have pad := Nat.pow_le_pow_left (Nat.le_add_right n k) d
  obtain ⟨hp,hl,hk,hy,repr⟩ := hr n hn (index b N) (by omega)
  have eq := encode_eq hp (by omega : 1 ≤ n) hl
  have h := reduction (selector p e) (b := b) (N := N) f n prog (by omega) hk.le
    (by rw [eq]; exact repr) (hs N high)
  refine ⟨hy,ht _,reindex f prog n k ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 9600001)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 9600001*k ≤ index b N by omega)).trans h

#print axioms sampled_decision
#print axioms reindex
#print axioms poly_charges
end Adjacent.Decision
