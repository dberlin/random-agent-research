module
public import DistNP

@[expose] public section
namespace Adjacent.FiniteMaps
open Finset Filter Layout Protocol Adjacent.Uniform Machine Portfolio External Decision Adjacent.Runtime Hash
set_option synthInstance.maxSize 512
variable {b c N s n k p e : ℕ}

/-- Unlike a stream sampler, the program starts with the actual finite word
on its input stack. It can branch on the end of the word. -/
structure Map where
  input : ℕ → ℕ
  length : ℕ → ℕ
  eval : ∀ n, Word (input n) → Word (length n)
  inputBound : PolyLength input
  lengthBound : PolyLength length
  inputEffective : ComputableLength input
  lengthEffective : ComputableLength length
  program : ℕ
  exponent : ℕ
  uniform : ∀ n x, output program n (List.ofFn x) (fun _ => false) (clock exponent n) =
    some (List.ofFn (eval n x))

def parameter (n k : ℕ) := Nat.pair n k + 1

theorem pair_bound (n k : ℕ) : parameter n k ≤ (1+n+k)^2 := by
  unfold parameter Nat.pair
  split <;> nlinarith

variable (f : Map)

def Map.pad (n : ℕ) := Nat.pair 1 f.program + 1 + (1+n+f.input n)^2 +
    f.input n + f.length n + clock f.exponent n

theorem Map.padded : PolyLength f.pad :=
  poly_add (poly_add (poly_add (poly_add (poly_const (Nat.pair 1 f.program + 1))
    (poly_pow 2 (poly_add (poly_add (poly_const 1) poly_id) f.inputBound)))
    f.inputBound) f.lengthBound) (poly_pow f.exponent (poly_add poly_id (poly_const 2)))

def headerCode (program s n k : ℕ) := code s (Nat.pair 1 program) (parameter n k)

theorem represented (hs : f.pad n < s) (x : Word s) :
    command universal (headerCode f.program s n (f.input n)) x =
      tag s (List.ofFn (f.eval n (front (f.input n) (tapeOf x)))) := by
  unfold Map.pad at hs
  have hparam := pair_bound n (f.input n)
  rw [headerCode,encode_eq (by omega : Nat.pair 1 f.program + 1 ≤ s)
    (by unfold parameter; omega : 1 ≤ parameter n (f.input n)) (by omega)]
  apply universal_code
  · simp only [dispatch,parameter,Nat.add_sub_cancel,Nat.unpair_pair,ite_eq_left (by omega : f.input n ≤ s)]
    exact stable (f.uniform n _) (by omega)
  rw [List.length_ofFn]; omega

def inverse (n : ℕ) (y : Word (f.length n)) (out : List Bool) :=
  ∃ u, List.ofFn u = out ∧ f.eval n u = y

abbrev R (b c e N : ℕ) := TrialTape (clock e) b c N

def attempt (b c p e program n guess N : ℕ) (y : List Bool) (r : R b c e N) :=
  let s := index b N
  let key := headerCode program s n guess
  let finder := Scan.finder 1 (selector p e) b c N
  let w := Scan.answer key 1 finder (tag s y) r
  List.ofFn (front guess (tapeOf (witnessParts s w).1))

def failure (b c p e n N : ℕ) (z : Word (f.input n) × R b c e N) :=
  let y := f.eval n z.1
  ¬ inverse f n y (attempt b c p e f.program n (f.input n) N (List.ofFn y) z.2)

theorem attempt_bound (hs : f.pad n < index b N) (large : 2 ≤ index b N)
    (hw : (index b N)^5 * count (miss Compute.policy 1 (selector p e) b c N) ≤
      2 * Fintype.card (Query (index b N) × Randomness (clock e) b N c)) :
    index b N * count (failure f b c p e n N) ≤
      9600001 * Fintype.card (Word (f.input n) × R b c e N) := by
  let s := index b N
  let key := headerCode f.program s n (f.input n)
  let F := Uniform.finder Compute.policy 1 (selector p e) b c N
  have hi : f.input n < s := by unfold s; unfold Map.pad at hs; omega
  have hl : f.length n < s := by unfold s; unfold Map.pad at hs; omega
  apply pad_transfer hi.le _ (externalError universal Compute.accept key 1 F) _
    (external_search universal Compute.accept key 1 F large hw)
  intro z bad
  let y := f.eval n (front (f.input n) (tapeOf z.1))
  have eq : command universal key z.1 = tag s (List.ofFn y) := represented f hs z.1
  constructor
  · refine ⟨(witnessParts s).symm (z.1,fun _ => false),?_⟩
    simp [validExternal]
  intro solved
  let w := solve universal Compute.accept key 1 F (tag s (List.ofFn y)) z.2
  let x := (witnessParts s w).1
  have same : command universal key x = tag s (List.ofFn y) := by
    change validExternal _ _ _ (command universal key z.1)
      (solve universal Compute.accept key 1 F (command universal key z.1) z.2) at solved
    rw [eq] at solved
    exact solved.1
  have correct := (represented f hs x).symm.trans same
  apply bad
  refine ⟨front (f.input n) (tapeOf x),?_,?_⟩
  · simp only [attempt,Scan.finder_eq,Scan.answer_eq]; rfl
  exact List.ofFn_injective (tag_injective (by rw [List.length_ofFn]; exact hl)
    (by rw [List.length_ofFn]; exact hl) correct)

/-- Guessing the length uses only a public polynomial upper bound. A
correct guess gets at least one entire fiber, not conditional high success
for a guessed preimage of arbitrary length. -/
theorem guess_fiber {X : Type} [Fintype X] (a : ℕ) (P : ℕ → X → Prop)
    (h : k ≤ a) :
    count (P k) ≤ count (fun z : Label (a+1) × X => P (choose z.1 (a+1)) z.2) := by
  classical
  let inject := fun x : X => (label (a+1) k,x)
  apply card_le_card_of_injOn inject
  · intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change P (choose (label (a+1) k) (a+1)) x
    rw [label_exact (Nat.lt_succ_of_le h)]
    exact (mem_filter.mp hx).2
  exact fun _ _ _ _ eq => congrArg Prod.snd eq

/-- Physical successes are pushed to external lengths without changing the
frequency or allowing a different algorithm at each external parameter. -/
theorem project_lengths (kind : Frequency) (b d : ℕ) (hb : 0 < b) (hd : 0 < d)
    {P : ℕ → Prop} (h : kind.lengths P) :
    kind.lengths (fun n => ∃ N, n^d ≤ index b N ∧ index b N < (n+1)^d ∧ P N) := by
  cases kind with
  | eventual =>
    obtain ⟨m,hm⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨m,fun n hn => ⟨base b (n^d),?_,?_,hm _ ?_⟩⟩
    · rw [index_base hb]
    · rw [index_base hb]; exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hd.ne'
    apply hn.trans
    apply (Nat.le_self_pow hd.ne' n).trans
    have k : index b (base b (n^d)) ≤ base b (n^d) := Nat.findGreatest_le _
    rwa [index_base hb] at k
  | infinitelyOften =>
    apply frequently_atTop.mpr
    intro m
    obtain ⟨N,hN,hp⟩ := frequently_atTop.mp h (base b (m^d))
    let s := index b N
    let pred := fun n : ℕ => n^d ≤ s
    let : DecidablePred pred := fun n => inferInstanceAs (Decidable (n^d ≤ s))
    let n := Nat.findGreatest pred s
    have hs : m^d ≤ s := le_index hb hN
    have hl := (Nat.le_self_pow hd.ne' m).trans hs
    have hm : m ≤ n := Nat.le_findGreatest hl hs
    have ok : n^d ≤ s := Nat.findGreatest_spec (P := pred) hl hs
    refine ⟨n,hm,N,ok,?_,hp⟩
    by_contra! no
    have large : n+1 ≤ s := (Nat.le_self_pow hd.ne' _).trans no
    exact Nat.not_succ_le_self n (Nat.le_findGreatest large no)

#print axioms project_lengths
#print axioms represented
#print axioms attempt_bound
#print axioms guess_fiber
end Adjacent.FiniteMaps
