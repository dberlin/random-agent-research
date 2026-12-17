module
public import Formula

@[expose] public section
namespace Adjacent.DistNP
open Finset Filter Layout Protocol Adjacent.Uniform Machine Formula Portfolio External Decision Adjacent.Runtime
set_option synthInstance.maxSize 512
variable {b c N s n k : ℕ}

/-- Uniform existential Boolean formula verifiers. The primary variables
are the actual input bits, followed by the witness (including any internal
wire values). One program prints the same verifier for every input length n,
independently of the sampler and error tolerance. -/
abbrev Predicate := ∀ n, Word n → Prop

def NP (L : Predicate) :=
  ∃ (v t : ℕ) (F : ℕ → Expr), ∀ n,
    output v n [] (fun _ => false) (clock t n) = some (encode (F n)) ∧
    ∀ x : Word n, L n x ↔ Language (F n) (List.ofFn x)

structure Sampler where
  bits : ℕ → ℕ
  draw : ∀ n, Word (bits n) → Word n
  bounded : PolyLength bits
  effective : ComputableLength bits
  uniform : Generated bits (fun n => n) draw

structure Scheme where
  p : ℕ
  e : ℕ
  c : ℕ
  prog : ℕ
  v : ℕ
  t : ℕ
  b : ℕ
  d : ℕ
  start : ℕ
  empty : Bool
  zero : Bool
  one : Bool

def Scheme.length (A : Scheme) (n k : ℕ) := lengthAt A.b A.d A.start (n+k)
def Scheme.coins (A : Scheme) (n k : ℕ) :=
  let N := A.length n k
  seedBits (index A.b N) N A.c A.e

def small (u v w : Bool) {n : ℕ} (x : Word n) :=
  if h : 0 < n then if x ⟨0,h⟩ then w else v else u

def Scheme.answer (A : Scheme) (n k : ℕ) (x : Word n) (r : Word (A.coins n k)) :=
  if n < 2 then small A.empty A.zero A.one x else
  let out := output A.v n [] (fun _ => false) (clock A.t n)
  let data := compileInput (List.ofFn x) (out.getD [])
  Decision.run A.b A.c (A.length n k) A.p A.e A.prog n data r

def Scheme.error (A : Scheme) (L : Predicate) (D : Sampler) (n k : ℕ)
    (z : Word (D.bits n) × Word (A.coins n k)) :=
  let x := D.draw n z.1
  ¬(A.answer n k x z.2 = true ↔ L n x)

def Scheme.work (A : Scheme) (n k : ℕ) :=
  Decision.cost A.b A.c A.d A.start A.p A.e (n+k) +
    (clock A.t n*(A.v+64) + 64*(1+n)^2 + 8*(n+clock A.t n) + 8)

theorem Scheme.polynomial (A : Scheme) :
    ∃ e, ∀ n k, A.work n k + A.coins n k ≤ clock e (n+k) := by
  have cost := cost_poly A.b A.c A.d A.start A.p A.e
  have clk := poly_pow A.t (poly_add poly_id (poly_const 2))
  have side := poly_add (poly_add (poly_add (poly_mul clk (poly_const (A.v+64)))
    (poly_mul (poly_const 64) (poly_pow 2 (poly_add (poly_const 1) poly_id))))
    (poly_mul (poly_const 8) (poly_add poly_id clk))) (poly_const 8)
  obtain ⟨e,he⟩ := poly_add (poly_add cost side) cost
  refine ⟨e,fun n k => le_trans ?_ (he (n+k))⟩
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    unfold clock
    gcongr <;> omega
  exact Nat.le_add_left _ _

/-- The formula and sampler are executed side by side. No algorithm reads
the sampler's declared tape length. The latter is used only to restrict
uniform seeds in the distributional proof. -/
def padding (D : Sampler) (prog v a t n : ℕ) :=
  Nat.pair (v+2) prog + 1 + n + D.bits n + 2*clock a n + 2*clock t n +
    16*(1+n)^2 + 2*(n+clock t n)

theorem padding_poly (D : Sampler) (prog v a t : ℕ) : PolyLength (padding D prog v a t) := by
  have clk (i : ℕ) := poly_pow i (poly_add poly_id (poly_const 2))
  have two := poly_const 2
  exact poly_add (poly_add (poly_add (poly_add (poly_add (poly_add
    (poly_const (Nat.pair (v+2) prog + 1)) poly_id) D.bounded)
    (poly_mul two (clk a))) (poly_mul two (clk t)))
    (poly_mul (poly_const 16) (poly_pow 2 (poly_add (poly_const 1) poly_id))))
    (poly_mul two (poly_add poly_id (clk t)))

theorem output_length {p t : ℕ} {y : List Bool}
    (h : output p n [] (fun _ => false) t = some y) : y.length ≤ n+t := by
  have bound := (state_bound p n (fun _ => false) t).2.2 0
  unfold output at h
  dsimp only at h
  split at h
  · rw [← Option.some.inj h]; exact bound
  contradiction

variable {D : Sampler} {v t prog a : ℕ} {F : ℕ → Expr}

theorem represented (hn : 2 ≤ n) (hs : padding D prog v a t n < s)
    (generate : output v n [] (fun _ => false) (clock t n) = some (encode (F n)))
    (draw : ∀ tape, output prog n [] tape (clock a n) =
      some (List.ofFn (D.draw n (front (D.bits n) tape)))) :
    let data := fun x : Word n => compileInput (List.ofFn x) (encode (F n))
    (∀ x, (data x).length < s) ∧
    ∀ z : Word s, Hash.command universal (code s (Nat.pair (v+2) prog) n) z =
      tag s (data (D.draw n (front (D.bits n) (tapeOf z)))) := by
  intro data
  unfold padding at hs
  have len (x : Word n) : (data x).length < s := by
    have h := compile_le (List.ofFn x) (encode (F n))
    rw [List.length_ofFn] at h
    have := output_length generate
    unfold data; omega
  refine ⟨len,fun z => ?_⟩
  rw [encode_eq (by omega : Nat.pair (v+2) prog + 1 ≤ s) (by omega : 1 ≤ n) (by omega)]
  apply universal_code _ _ _ _ _ _ _ (len _)
  have a' := stable (draw (tapeOf z)) (by omega : clock a n ≤ s/2)
  have t' := stable generate (by omega : clock t n ≤ s/2)
  simp only [dispatch,a',t',List.length_ofFn,ite_eq_left (by omega : 16*(1+n)^2 ≤ s),data]

/-- The answer uses just three hardwired bits on the two exceptional lengths. -/
theorem tiny (L : Predicate) : ∃ u v w, ∀ n < 2, ∀ x : Word n,
    small u v w x = true ↔ L n x := by
  classical
  refine ⟨decide (L 0 (fun _ => false)),decide (L 1 (fun _ => false)),
    decide (L 1 (fun _ => true)),fun n hn x => ?_⟩
  obtain rfl|rfl : n = 0 ∨ n = 1 := by omega
  · have h : x = (fun _ => false) := funext fun i => Fin.elim0 i
    simp [h,small]
  have eq : x = (fun _ => x 0) := funext fun i => congrArg x (Subsingleton.elim _ _)
  rw [eq]
  cases x 0 <;> simp [small]

variable {L : Predicate}

theorem stage_transfer (A : Scheme) (hn : 2 ≤ n) (f : Expr)
    (seed : D.bits n ≤ index A.b (A.length n k))
    (gen : output A.v n [] (fun _ => false) (clock A.t n) = some (encode f))
    (meaning : ∀ x : Word n, L n x ↔ Language f (List.ofFn x))
    (len : ∀ x : Word n, (compileInput (List.ofFn x) (encode f)).length < index A.b (A.length n k))
    (rep : ∀ z : Word (index A.b (A.length n k)),
      Hash.command universal (code _ A.prog n) z = tag _
        (compileInput (List.ofFn (D.draw n (front (D.bits n) (tapeOf z)))) (encode f)))
    (ok : let N := A.length n k
          let s := index A.b N
          s^5 * count (miss Compute.policy 0 (selector A.p A.e) A.b A.c N) ≤
            2 * Fintype.card (Query s × Randomness (clock A.e) A.b N A.c))
    (prec : 9600001*k ≤ index A.b (A.length n k)) :
    k * count (A.error L D n k) ≤ Fintype.card (Word (D.bits n) × Word (A.coins n k)) := by
  let N := A.length n k
  let s := index A.b N
  let P := code s A.prog n
  let B := selector A.p A.e
  let find := Uniform.finder Compute.policy 0 B A.b A.c N
  let y := fun x : Word n => compileInput (List.ofFn x) (encode f)
  let bad := fun z : Word (D.bits n) × TrialTape (clock A.e) A.b A.c N =>
    ¬(External.decideAt B A.b A.c N A.prog n (y (D.draw n z.1)) z.2 = true ↔ L n (D.draw n z.1))
  have hs : 2 ≤ s := by
    have h := len (fun _ => false)
    simp only [compileInput,numeral,List.length_append,List.length_replicate,
      List.length_singleton,List.length_ofFn] at h
    unfold s N
    omega
  have bound : s * count bad ≤ 9600001 * Fintype.card (Word (D.bits n) × TrialTape (clock A.e) A.b A.c N) := by
    apply pad_transfer seed bad (externalError universal Compute.accept P 0 find) _
      (external_search universal Compute.accept P 0 find hs ok)
    intro z hz
    apply wrong P find _ _ _ (rep z.1)
    intro h
    exact hz (h.trans ((compiled_iff _ _ (len _)).trans (meaning _).symm))
  let E : Word (D.bits n) × Word (A.coins n k) ≃
      Word (D.bits n) × TrialTape (clock A.e) A.b A.c N :=
    (Equiv.refl (Word (D.bits n))).prodCongr (tapes A.b A.c N A.e)
  have countLe : count (A.error L D n k) ≤ count bad := by
    apply Hash.change_tape E
    intro z hz
    simp only [Scheme.error,Scheme.answer,ite_eq_right (not_lt.mpr hn),gen,Option.getD_some,
      Decision.run,Scan.decide_eq] at hz
    exact hz
  rw [Fintype.card_congr E]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 9600001)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul prec countLe).trans bound

/-- A single executable scheme and clock, chosen before both length and
inverse tolerance. The predicate `L` on the original input is unchanged.
The two fair words in the product are independent. -/
theorem distributional_decision (hb : 0 < b) (win : E₀ b) (hL : NP L) (D : Sampler) :
    ∃ (A : Scheme) (time : ℕ), ∀ n k : ℕ,
      A.work n k + A.coins n k ≤ clock time (n+k) ∧
      k * count (A.error L D n k) ≤ Fintype.card (Word (D.bits n) × Word (A.coins n k)) := by
  obtain ⟨p,e,hw⟩ := win
  obtain ⟨c,hc⟩ := selector_to_question Compute.policy .eventual hb 0 (selector p e) hw
  obtain ⟨start,hs⟩ := eventually_atTop.mp hc
  obtain ⟨v,t,F,g⟩ := hL
  obtain ⟨prog,a,draw⟩ := D.uniform
  obtain ⟨d,large⟩ := dominates (padding_poly D prog v a t)
  obtain ⟨u,z,o,hsmall⟩ := tiny L
  let A : Scheme := ⟨p,e,c,Nat.pair (v+2) prog,v,t,b,d,start,u,z,o⟩
  obtain ⟨time,ht⟩ := A.polynomial
  refine ⟨A,time,fun n k => ⟨ht n k,?_⟩⟩
  by_cases h : n < 2
  · have no (w : Word (D.bits n) × Word (A.coins n k)) : ¬A.error L D n k w := by
      intro err
      apply err
      unfold Scheme.answer
      rw [ite_eq_left h]
      exact hsmall n h _
    have zero : count (A.error L D n k) = 0 := by
      classical
      apply card_eq_zero.mpr
      ext w
      exact iff_of_false (fun hw => no w (mem_filter.mp hw).2) (notMem_empty _)
    rw [zero,Nat.mul_zero]
    exact Nat.zero_le _
  have hn : 2 ≤ n := le_of_not_gt h
  let N := A.length n k
  have eq : index b N = start + 2 + (n+k)^d + 9600001*(n+k) := index_base hb _
  have high : start ≤ N := by
    have : index b N ≤ N := Nat.findGreatest_le _
    omega
  have pad : padding D prog v a t n < index b N := by
    have l := large n hn
    have := Nat.pow_le_pow_left (Nat.le_add_right n k) d
    omega
  have seed : D.bits n ≤ index b N := by unfold padding at pad; omega
  obtain ⟨gen,meaning⟩ := g n
  obtain ⟨len,rep⟩ := represented (F := F) hn pad gen (draw n)
  exact stage_transfer A hn (F n) seed gen meaning len rep (hs N high)
    (show 9600001*k ≤ index b N by omega)

#print axioms distributional_decision
#print axioms stage_transfer
#print axioms represented
end Adjacent.DistNP
