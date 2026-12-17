module
public import Breakers

@[expose] public section
namespace Adjacent.Forward
open Finset Filter Layout Protocol Adjacent.Uniform Machine Formula Portfolio External Decision
open Adjacent.Runtime DistNP FiniteMaps
set_option synthInstance.maxSize 512
variable {b c e N n k t : ℕ} {L : Predicate} (A : Selector (clock e))

/-- In the scan schedule the selector is a subroutine, not a simulated
program. Its full time and tape allowance are both `clock e N`. Setting
the extra code-lookup charge to zero retains this entire allowance, the
physical installation and mask traversal, and the verification scans. -/
theorem subroutine_charge (e b N : ℕ) :
    let s := index b N
    (1+2*s) * (clock e N + (N+1)*(1+64*(s^6*header s)) +
      (workCap b N + (N+1)*(N+1))) + verifyCap s ≤ attemptWork 0 e b N := by
  dsimp only [attemptWork]
  gcongr
  omega

/-- Only fixed integers and the three answers for lengths zero and one.
The sampled word, not its generating tape, is supplied to the algorithm. -/
structure Decider where
  b : ℕ
  c : ℕ
  d : ℕ
  start : ℕ
  sampler : ℕ
  verifier : ℕ
  time : ℕ
  empty : Bool
  zero : Bool
  one : Bool

namespace Decider
variable (D : Decider)

def program := Nat.pair (D.verifier+2) D.sampler
def stageAt (n k : ℕ) := lengthAt D.b D.d D.start (n+k)
def bits (e n k : ℕ) :=
  let N := D.stageAt n k
  seedBits (index D.b N) N D.c e

/-- Reuse the physical scan and uniform formula compilation schedules. -/
def schedule (e : ℕ) : Scheme :=
  ⟨0,e,D.c,D.program,D.verifier,D.time,D.b,D.d,D.start,D.empty,D.zero,D.one⟩

def Fits (e t : ℕ) := ∀ n k,
  (D.schedule e).work n k + D.bits e n k ≤ clock t (n+k)

theorem polynomial (e : ℕ) : ∃ t, D.Fits e t := (D.schedule e).polynomial

theorem enough (h : D.Fits e t) (n k : ℕ) :
    D.bits e n k ≤ clock t (n+k) := (Nat.le_add_left ..).trans (h n k)
end Decider

def decide (D : Decider) (t n k : ℕ) (x : Word n) (u : Word (clock t (n+k))) : Bool :=
  if n < 2 then small D.empty D.zero D.one x else
  let N := D.stageAt n k
  let out := output D.verifier n [] (fun _ => false) (clock D.time n)
  let y := compileInput (List.ofFn x) (out.getD [])
  let r := tapes D.b D.c N e (front (D.bits e n k) (tapeOf u))
  Scan.decideAt A D.b D.c N D.program n y r

/-- The extra suffix of the fair word is independent. This equivalence
also unpacks the used prefix into the individual external trials. -/
private theorem pad_error {X Y : Type} [Fintype X] [Fintype Y] {m u : ℕ}
    (h : m ≤ u) (pack : Word m ≃ Y) (P : X × Y → Prop) (Q : X × Word u → Prop)
    (imp : ∀ z, Q z → P (z.1,pack (front m (tapeOf z.2))))
    (le : k * count P ≤ Fintype.card (X × Y)) :
    k * count Q ≤ Fintype.card (X × Word u) := by
  let E : X × Word u ≃ (X × Y) × Word (u-m) :=
    ((Equiv.refl X).prodCongr (prefixEquiv h)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.refl X).prodCongr pack).prodCongr (Equiv.refl _)))
  have sub : count Q ≤ count (fun z => P (E z).1) := by
    apply Uniform.count_le
    intro z hz
    have hp := imp z hz
    rw [← prefix_eq h] at hp
    exact hp
  rw [Hash.sampled_first] at sub
  rw [Fintype.card_congr E,Fintype.card_prod]
  exact (Nat.mul_le_mul_left k sub).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ le)

theorem distributional_decision (hb : 0 < b)
    (win : Noticeable .eventual (CertWin Compute.search Compute.inversion b 0 A))
    (hL : NP L) (S : Sampler) :
    ∃ D t, D.Fits e t ∧ ∀ n k : ℕ,
      k * count (fun z : Word (S.bits n) × Word (clock t (n+k)) =>
        ¬(decide A D t n k (S.draw n z.1) z.2 = true ↔ L n (S.draw n z.1))) ≤
        Fintype.card (Word (S.bits n) × Word (clock t (n+k))) := by
  obtain ⟨c,hc⟩ := selector_to_question Compute.policy .eventual hb 0 A win
  obtain ⟨start,hs⟩ := eventually_atTop.mp hc
  obtain ⟨v,a,F,hF⟩ := hL
  obtain ⟨p,j,draw⟩ := S.uniform
  obtain ⟨d,large⟩ := dominates (padding_poly S p v j a)
  obtain ⟨u,z,o,hsmall⟩ := tiny L
  let D : Decider := ⟨b,c,d,start,p,v,a,u,z,o⟩
  obtain ⟨t,ht⟩ := D.polynomial e
  refine ⟨D,t,ht,fun n k => ?_⟩
  by_cases h : n < 2
  · have ok (x : Word n) (r : Word (clock t (n+k))) :
        decide A D t n k x r = true ↔ L n x := by
      rw [decide,ite_eq_left h]
      exact hsmall n h x
    simp [count,ok]
  have hn : 2 ≤ n := le_of_not_gt h
  let N := D.stageAt n k
  let s := index b N
  have eq : s = start + 2 + (n+k)^d + 9600001*(n+k) := index_base hb _
  have high : start ≤ N := by
    have : s ≤ N := Nat.findGreatest_le _
    omega
  have pad : padding S p v j a n < s := by
    have := large n hn
    have := Nat.pow_le_pow_left (Nat.le_add_right n k) d
    omega
  have seed : S.bits n ≤ s := by unfold padding at pad; omega
  obtain ⟨gen,meaning⟩ := hF n
  obtain ⟨len,rep⟩ := DistNP.represented (F := F) hn pad gen (draw n)
  let y := fun x : Word n => compileInput (List.ofFn x) (encode (F n))
  let bad := fun w : Word (S.bits n) × TrialTape (clock e) b c N =>
    ¬(External.decideAt A b c N D.program n (y (S.draw n w.1)) w.2 = true ↔ L n (S.draw n w.1))
  apply pad_error (D.enough ht n k) (tapes b c N e) bad
  · intro w hw
    simp only [decide,ite_eq_right h,show D.verifier = v from rfl,show D.time = a from rfl,
      gen,Option.getD_some,Scan.decide_eq] at hw
    exact hw
  let key := code s D.program n
  let find := Uniform.finder Compute.policy 0 A b c N
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 9600001)
  rw [← Nat.mul_assoc]
  apply (Nat.mul_le_mul_right _ (show 9600001*k ≤ s by omega)).trans
  apply pad_transfer seed bad (externalError universal Compute.accept key 0 find) _
    (external_search universal Compute.accept key 0 find (by omega) (hs N high))
  intro w hw
  apply wrong key find _ _ _ (rep w.1)
  intro he
  exact hw (he.trans ((compiled_iff _ _ (len _)).trans (meaning _).symm))

/-- Stage, guess and tape parameters of the one inverter used at every
length. Neither a length program nor the map itself is an oracle. -/
structure Inverter where
  b : ℕ
  d : ℕ
  c : ℕ
  program : ℕ
  bound : ℕ
  tape : ℕ

namespace Inverter
variable (I : Inverter)

def schedule (e : ℕ) : Breaker :=
  ⟨I.b,I.d,I.c,0,e,I.program,I.bound,I.tape⟩

def limit (n : ℕ) := physicalLimit I.b I.d n

def bits (n : ℕ) :=
  Nat.clog 2 (I.limit n + 1) + (Nat.clog 2 (clock I.bound n + 1) + clock I.tape n)

abbrev Coins (n : ℕ) :=
  Hash.Label (I.limit n + 1) × Hash.Label (clock I.bound n + 1) × Word (clock I.tape n)

def pack (n : ℕ) : Word (I.bits n) ≃ I.Coins n :=
  (Hash.split _ _).trans ((Equiv.refl _).prodCongr (Hash.split _ _))

/-- Include both guesses and reserve a full traversal of the supplied
list per access, including when the guessed stage is too small for it. -/
def work (e n N length : ℕ) :=
  ((I.schedule e).work n N + 1)*(1+length) +
    64*(I.d+I.b+1)*(I.limit n + clock I.bound n + n + 1)^2

def Fits (e t o : ℕ) := ∀ n N, N ≤ I.limit n →
  seedBits (index I.b N) N I.c e ≤ clock I.tape n ∧
  ∀ l ≤ clock o n, I.work e n N l + I.bits n ≤ clock t n

theorem polynomial (e o : ℕ)
    (tape : ∀ n N, N ≤ I.limit n → seedBits (index I.b N) N I.c e ≤ clock I.tape n) :
    ∃ t, I.Fits e t o := by
  obtain ⟨u,hu⟩ := (I.schedule e).bounded
  have clk (i : ℕ) : PolyLength (clock i) := ⟨i,fun _ => le_rfl⟩
  have one := poly_const 1
  have m := poly_limit I.b I.d
  have coins : PolyLength I.bits := poly_add (poly_clog (poly_add m one))
    (poly_add (poly_clog (poly_add (clk I.bound) one)) (clk I.tape))
  have setup := poly_mul (poly_const (64*(I.d+I.b+1)))
    (poly_pow 2 (poly_add (poly_add (poly_add m (clk I.bound)) poly_id) one))
  obtain ⟨t,ht⟩ := poly_add
    (poly_add (poly_mul (poly_add (clk u) one) (poly_add one (clk o))) setup) coins
  refine ⟨t,fun n N h => ⟨tape n N h,fun l hl => le_trans ?_ (ht n)⟩⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul
    (Nat.add_le_add_right (hu n N h) 1) (Nat.add_le_add_left hl 1)) le_rfl) le_rfl

theorem enough {o : ℕ} (h : I.Fits e t o) (n : ℕ) :
    I.bits n ≤ clock t n :=
  (Nat.le_add_left ..).trans ((h n 0 (Nat.zero_le _)).2 0 (Nat.zero_le _))
end Inverter

def attempt (b c program n guess N : ℕ) (y : List Bool) (r : R b c e N) : List Bool :=
  let s := index b N
  let key := headerCode program s n guess
  let w := Scan.answer key 1 (Scan.finder 1 A b c N) (tag s y) r
  List.ofFn (front guess (tapeOf (Hash.witnessParts s w).1))

def atGuess (I : Inverter) (n : ℕ) (y : List Bool) (N g : ℕ) (u : Word (clock I.tape n)) :=
  let r := front (seedBits (index I.b N) N I.c e) (tapeOf u)
  attempt A I.b I.c I.program n g N y (tapes I.b I.c N e r)

def fromGuesses (I : Inverter) (n : ℕ) (y : List Bool) (u : I.Coins n) : List Bool :=
  atGuess A I n y (Hash.choose u.1 (I.limit n + 1))
    (Hash.choose u.2.1 (clock I.bound n + 1)) u.2.2

def invert (I : Inverter) (t n : ℕ) (y : List Bool) (u : Word (clock t n)) : List Bool :=
  fromGuesses A I n y (I.pack n (front (I.bits n) (tapeOf u)))

variable (f : FiniteMaps.Map)

/-- Only the proof uses the true seed length and a good physical stage.
Matching a tagged image suffices; no equality with the sampled seed is
required. -/
private theorem at_stage (hs : f.pad n < index b N) (large : 19200002 ≤ index b N)
    (hw : (index b N)^5 * count (miss Compute.policy 1 A b c N) ≤
      2 * Fintype.card (Query (index b N) × Randomness (clock e) b N c)) :
    Fintype.card (Word (f.input n) × R b c e N) ≤
      2 * count (fun z : Word (f.input n) × R b c e N =>
        let y := f.eval n z.1
        inverse f n y (attempt A b c f.program n (f.input n) N (List.ofFn y) z.2)) := by
  let s := index b N
  let P := fun z : Word (f.input n) × R b c e N =>
    let y := f.eval n z.1
    inverse f n y (attempt A b c f.program n (f.input n) N (List.ofFn y) z.2)
  suffices few : s * count (fun z => ¬P z) ≤
      9600001 * Fintype.card (Word (f.input n) × R b c e N) by
    simpa only [not_not] using half_success _ large few
  let key := headerCode f.program s n (f.input n)
  let F := Uniform.finder Compute.policy 1 A b c N
  have hi : f.input n < s := by unfold s; unfold FiniteMaps.Map.pad at hs; omega
  have hl : f.length n < s := by unfold s; unfold FiniteMaps.Map.pad at hs; omega
  apply pad_transfer hi.le _ (externalError universal Compute.accept key 1 F) _
    (external_search universal Compute.accept key 1 F (by unfold s; omega) hw)
  intro z bad
  let y := f.eval n (front (f.input n) (tapeOf z.1))
  have eq : Hash.command universal key z.1 = tag s (List.ofFn y) := FiniteMaps.represented f hs z.1
  constructor
  · refine ⟨(Hash.witnessParts s).symm (z.1,fun _ => false),?_⟩
    simp [Hash.validExternal]
  intro solved
  let w := solve universal Compute.accept key 1 F (tag s (List.ofFn y)) z.2
  let x := (Hash.witnessParts s w).1
  have same : Hash.command universal key x = tag s (List.ofFn y) := by
    change Hash.validExternal _ _ _ (Hash.command universal key z.1)
      (solve universal Compute.accept key 1 F (Hash.command universal key z.1) z.2) at solved
    rw [eq] at solved
    exact solved.1
  apply bad
  refine ⟨front (f.input n) (tapeOf x),?_,?_⟩
  · simp only [attempt,Scan.finder_eq,Scan.answer_eq]; rfl
  exact List.ofFn_injective (tag_injective (by rw [List.length_ofFn]; exact hl)
    (by rw [List.length_ofFn]; exact hl) ((FiniteMaps.represented f hs x).symm.trans same))

/-- The loss is the size of the two label spaces times two. Unused
random bits, both inside and outside the guessed experiment, cost nothing. -/
private theorem guessed_stage (I : Inverter) {o : ℕ} (fit : I.Fits e t o)
    (prog : I.program = f.program) (hi : f.input n ≤ clock I.bound n)
    (hn : N ≤ I.limit n) (hs : f.pad n < index I.b N) (large : 19200002 ≤ index I.b N)
    (hw : (index I.b N)^5 * count (miss Compute.policy 1 A I.b I.c N) ≤
      2 * Fintype.card (Query (index I.b N) × Randomness (clock e) I.b N I.c)) :
    Fintype.card (Word (clock t n) × Word (f.input n)) ≤
      loss (I.schedule e) n * count (fun z : Word (clock t n) × Word (f.input n) =>
        let y := f.eval n z.2
        inverse f n y (invert A I t n (List.ofFn y) z.1)) := by
  let X := Word (f.input n)
  let T := Word (clock I.tape n)
  let P := fun z : X × R I.b I.c e N =>
    let y := f.eval n z.1
    inverse f n y (attempt A I.b I.c f.program n (f.input n) N (List.ofFn y) z.2)
  let Q := fun z : I.Coins n × X =>
    let y := f.eval n z.2
    inverse f n y (fromGuesses A I n (List.ofFn y) z.1)
  let read := tapes I.b I.c N e
  have ok := transport read P (at_stage A f hs large hw)
  have enlarged := enlarge (fit n N hn).1 _ ok
  let ih := Hash.label (I.limit n + 1) N
  let ig := Hash.label (clock I.bound n + 1) (f.input n)
  have sub : count (fun z : X × T => P (z.1,read (front _ (tapeOf z.2)))) ≤ count Q := by
    apply fiber ih ig
    intro z hz
    have g : Hash.choose ig (clock I.bound n + 1) = f.input n :=
      Hash.label_exact (Nat.lt_succ_of_le hi)
    have l : Hash.choose ih (I.limit n + 1) = N := Hash.label_exact (Nat.lt_succ_of_le hn)
    simp only [Q,fromGuesses,g,l]
    unfold atGuess
    rw [prog]
    exact hz
  have raw : Fintype.card (I.Coins n × X) ≤ loss (I.schedule e) n * count Q := by
    have cnt := enlarged.trans (Nat.mul_le_mul_left _ sub)
    have aux := Nat.mul_le_mul (Nat.mul_le_mul (label_size (I.limit n))
      (label_size (clock I.bound n))) cnt
    rw [Fintype.card_prod] at aux
    unfold Inverter.Coins
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    change _ ≤ 2*(2*(I.limit n + 1))*(2*(clock I.bound n + 1))*count Q
    apply le_trans _ (le_trans aux _) <;> exact le_of_eq (by ring)
  have enough := I.enough fit n
  let E : Word (clock t n) × X ≃ (I.Coins n × X) × Word (clock t n - I.bits n) :=
    (expand enough).trans (((I.pack n).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
  have pad := Nat.mul_le_mul_right (Fintype.card (Word (clock t n - I.bits n))) raw
  rw [Nat.mul_assoc,← Hash.sampled_first E,← Fintype.card_prod,← Fintype.card_congr E] at pad
  apply pad.trans
  apply Nat.mul_le_mul_left
  apply Uniform.count_le
  intro z hz
  unfold invert
  rw [← prefix_eq enough]
  exact hz

/-- One program for the whole sequence. The polynomial window projects
both eventual and infinitely-often success, without computing the map's
length functions or testing whether either guess is correct. -/
theorem selector_to_inverter (kind : Frequency) (hb : 0 < b)
    (win : Noticeable kind (CertWin Compute.search Compute.inversion b 1 A)) :
    ∃ (I : Inverter) (t o r : ℕ), I.Fits e t o ∧ (∀ n, f.length n ≤ clock o n) ∧
      kind.lengths (fun n => NotSmall n r (fun z : Word (clock t n) × Word (f.input n) =>
        inverse f n (f.eval n z.2) (invert A I t n (List.ofFn (f.eval n z.2)) z.1))) := by
  obtain ⟨c,hc⟩ := selector_to_question Compute.policy kind hb 1 A win
  obtain ⟨l,hl⟩ := f.inputBound
  obtain ⟨o,ho⟩ := f.lengthBound
  obtain ⟨j,hj⟩ := dominates f.padded
  let d := j+1
  have hd : 0 < d := Nat.succ_pos _
  have idx : PolyLength (index b) := poly_sub poly_id (fun _ => Nat.findGreatest_le _)
  obtain ⟨u,hu⟩ := poly_seed idx poly_id c e
  obtain ⟨w,hw⟩ := poly_comp (poly_pow u (poly_add poly_id (poly_const 2))) (poly_limit b d)
  let I : Inverter := ⟨b,d,c,f.program,l,w⟩
  obtain ⟨t,fit⟩ := I.polynomial e o (fun n N h =>
    (hu N).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right h 2) u).trans (hw n)))
  obtain ⟨r,hr⟩ := dominates (loss_poly (I.schedule e))
  refine ⟨I,t,o,r,fit,ho,Frequency.transfer (project_lengths kind b d hb hd hc) ?_⟩
  filter_upwards [eventually_ge_atTop 19200002] with n hn
  rintro ⟨N,hN,hN',hgood⟩
  have large : 19200002 ≤ index b N := hn.trans ((Nat.le_self_pow hd.ne' n).trans hN)
  have pad : f.pad n < index b N :=
    (hj n (by omega)).trans_le ((Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_succ j)).trans hN)
  have within : N ≤ physicalLimit b d n :=
    le_of_not_ge fun bad => (not_le.mpr hN') (le_index hb bad)
  exact (guessed_stage A f I fit rfl (hl n) within pad large hgood).trans
    (Nat.mul_le_mul_right _ (hr n (by omega)).le)

#print axioms subroutine_charge
#print axioms distributional_decision
#print axioms selector_to_inverter
end Adjacent.Forward
