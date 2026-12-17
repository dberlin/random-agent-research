module
public import FiniteMaps

@[expose] public section
namespace Adjacent.FiniteMaps
open Finset Filter Layout Protocol Adjacent.Uniform Machine Portfolio External Decision Adjacent.Runtime Hash
set_option synthInstance.maxSize 512
variable {b c N s n k p e : ℕ}

def physicalLimit (b d n : ℕ) := base b ((n+1)^d)

theorem poly_limit (b d : ℕ) : PolyLength (physicalLimit b d) := by
  have h := poly_pow d (poly_add poly_id (poly_const 1))
  apply poly_sub (poly_comp (operand_poly b) h)
  intro n
  apply candidate_bound b _ _ _ (by omega)
  exact (Nat.pow_le_pow_left (Nat.le_add_right ..) b).trans (Nat.le_add_right ..)

def physicalCharge (b c p e N : ℕ) :=
  charges (index b N) N c b p e + seedBits (index b N) N c e

theorem poly_physical (b c p e : ℕ) : PolyLength (physicalCharge b c p e) := by
  have hi : PolyLength (index b) := poly_sub poly_id fun _ => Nat.findGreatest_le _
  exact poly_add (poly_charges hi poly_id b c p e) (poly_seed hi poly_id c e)

structure Breaker where
  b : ℕ
  d : ℕ
  c : ℕ
  p : ℕ
  e : ℕ
  program : ℕ
  bound : ℕ
  tape : ℕ

variable (A : Breaker)

abbrev Breaker.coins (n : ℕ) := Label (physicalLimit A.b A.d n + 1) ×
  Label (clock A.bound n + 1) × Word (clock A.tape n)

def Breaker.atGuess (n : ℕ) (y : List Bool) (N g : ℕ) (u : Word (clock A.tape n)) :=
  let r := front (seedBits (index A.b N) N A.c A.e) (tapeOf u)
  attempt A.b A.c A.p A.e A.program n g N y (tapes A.b A.c N A.e r)

def Breaker.invert (n : ℕ) (y : List Bool) (u : A.coins n) : List Bool :=
  A.atGuess n y (choose u.1 (physicalLimit A.b A.d n + 1))
    (choose u.2.1 (clock A.bound n + 1)) u.2.2

def Breaker.wins (f : Map) (n : ℕ) (z : A.coins n × Word (f.input n)) :=
  let y := f.eval n z.2
  inverse f n y (A.invert n (List.ofFn y) z.1)

def loss (A : Breaker) (n : ℕ) := 2*(2*(physicalLimit A.b A.d n + 1))*(2*(clock A.bound n + 1))

theorem loss_poly : PolyLength (loss A) :=
  poly_mul (poly_mul (poly_const 2) (poly_mul (poly_const 2)
    (poly_add (poly_limit A.b A.d) (poly_const 1)))) (poly_mul (poly_const 2)
      (poly_add (poly_pow A.bound (poly_add poly_id (poly_const 2))) (poly_const 1)))

variable (f : Map)

theorem enlarge {X : Type} [Fintype X] {k t : ℕ} (h : k ≤ t)
    (B : X × Word k → Prop)
    (good : Fintype.card (X × Word k) ≤ 2 * count B) :
    Fintype.card (X × Word t) ≤ 2 * count (fun z : X × Word t => B (z.1,front k (tapeOf z.2))) := by
  let E : X × Word t ≃ (X × Word k) × Word (t-k) :=
    ((Equiv.refl _).prodCongr (prefixEquiv h)).trans (Equiv.prodAssoc _ _ _).symm
  have eq : (fun z : X × Word t => B (z.1,front k (tapeOf z.2))) = (fun z => B (E z).1) := by
    funext z
    rw [← prefix_eq h]; rfl
  rw [eq,sampled_first E,Fintype.card_congr E,Fintype.card_prod,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ good

theorem label_size (m : ℕ) : Fintype.card (Label (m+1)) ≤ 2*(m+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact clog_bound (Nat.succ_pos _)

theorem transport {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (e : Y ≃ Z) (P : X × Z → Prop) (h : Fintype.card (X × Z) ≤ 2*count P) :
    Fintype.card (X × Y) ≤ 2*count (fun z : X × Y => P (z.1,e z.2)) := by
  rw [Fintype.card_congr ((Equiv.refl X).prodCongr e)]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  apply change_tape ((Equiv.refl X).prodCongr e.symm)
  intro z hz
  change P (z.1,e (e.symm z.2))
  rw [Equiv.apply_symm_apply]; exact hz

theorem fiber {X H G T : Type} [Fintype X] [Fintype H] [Fintype G] [Fintype T]
    (i : H) (j : G) (P : X × T → Prop) (Q : (H × G × T) × X → Prop)
    (h : ∀ z, P z → Q ((i,j,z.2),z.1)) : count P ≤ count Q := by
  classical
  apply card_le_card_of_injOn (fun z : X × T => ((i,j,z.2),z.1))
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,h z (mem_filter.mp hz).2⟩
  intro z _ w _ eq
  exact congrArg (fun q : (H × G × T) × X => (q.2,q.1.2.2)) eq

theorem guessed (he : A.program = f.program)
    (hi : f.input n ≤ clock A.bound n) (hn : N ≤ physicalLimit A.b A.d n)
    (ht : seedBits (index A.b N) N A.c A.e ≤ clock A.tape n)
    (good : Fintype.card (Word (f.input n) × R A.b A.c A.e N) ≤
      2*count (fun z => ¬failure f A.b A.c A.p A.e n N z)) :
    Fintype.card (A.coins n × Word (f.input n)) ≤ loss A n * count (A.wins f n) := by
  let X := Word (f.input n)
  let T := Word (clock A.tape n)
  let B := fun z : X × Word (seedBits (index A.b N) N A.c A.e) =>
    ¬failure f A.b A.c A.p A.e n N (z.1,tapes A.b A.c N A.e z.2)
  have ok : Fintype.card (X × Word (seedBits (index A.b N) N A.c A.e)) ≤ 2 * count B :=
    transport (tapes A.b A.c N A.e) (fun z => ¬failure f A.b A.c A.p A.e n N z) good
  have enlarged := enlarge ht B ok
  let ih := label (physicalLimit A.b A.d n + 1) N
  let ig := label (clock A.bound n + 1) (f.input n)
  have sub : count (fun z : X × T => B (z.1,front _ (tapeOf z.2))) ≤ count (A.wins f n) := by
    apply fiber ih ig
    intro z hz
    have hi' : Hash.choose ig (clock A.bound n + 1) = f.input n :=
      label_exact (s := clock A.bound n + 1) (v := f.input n) (by omega)
    have hn' : Hash.choose ih (physicalLimit A.b A.d n + 1) = N :=
      label_exact (s := physicalLimit A.b A.d n + 1) (v := N) (by omega)
    simp only [Breaker.wins,Breaker.invert,hi',hn']
    unfold Breaker.atGuess
    rw [he]
    exact not_not.mp hz
  have cnt := enlarged.trans (Nat.mul_le_mul_left _ sub)
  have aux := Nat.mul_le_mul (Nat.mul_le_mul (label_size (physicalLimit A.b A.d n))
    (label_size (clock A.bound n))) cnt
  simp only [Breaker.coins,Fintype.card_prod] at aux ⊢
  unfold loss
  apply le_trans _ (le_trans aux _) <;> exact le_of_eq (by ring)

def Breaker.work (n N : ℕ) :=
  physicalCharge A.b A.c A.p A.e N + clock A.tape n + clock A.bound n +
    64*(1+physicalLimit A.b A.d n+clock A.bound n)^2

def Breaker.polynomial :=
  ∃ h, ∀ n N, N ≤ physicalLimit A.b A.d n → A.work n N ≤ clock h n

theorem Breaker.bounded : A.polynomial := by
  have hm := poly_limit A.b A.d
  have clk (t : ℕ) := poly_pow t (poly_add poly_id (poly_const 2))
  obtain ⟨u,hu⟩ := poly_physical A.b A.c A.p A.e
  have high := poly_comp (clk u) hm
  obtain ⟨e,he⟩ := poly_add (poly_add (poly_add high (clk A.tape)) (clk A.bound))
    (poly_mul (poly_const 64) (poly_pow 2 (poly_add (poly_add (poly_const 1) hm) (clk A.bound))))
  refine ⟨e,fun n N h => le_trans ?_ (he n)⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ((hu N).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) u)) le_rfl) le_rfl) le_rfl

def Selects (kind : Frequency) (b : ℕ) :=
  ∃ p e, Noticeable kind (CertWin Compute.search Compute.inversion b 1 (selector p e))

theorem half_success {X : Type} [Fintype X] (P : X → Prop) (h : 19200002 ≤ s)
    (few : s * count P ≤ 9600001 * Fintype.card X) :
    Fintype.card X ≤ 2*count (fun x => ¬ P x) := by
  have e := count_compl P
  have := (Nat.mul_le_mul_right (count P) h).trans few
  omega

/-- The same breaker is used at all lengths. It guesses both a physical
stage in the polynomial window and the input length, paying both factors
in its success exponent. It never runs the length-computing program. -/
theorem selector_to_inverter (kind : Frequency) (hb : 0 < b) (win : Selects kind b) :
    ∃ (A : Breaker) (r : ℕ), A.polynomial ∧
      kind.lengths (fun n => NotSmall n r (A.wins f n)) := by
  obtain ⟨p,e,hw⟩ := win
  obtain ⟨c,hc⟩ := selector_to_question Compute.policy kind hb 1 (selector p e) hw
  obtain ⟨l,hl⟩ := f.inputBound
  obtain ⟨j,hj⟩ := dominates f.padded
  let d := j+1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨u,hu⟩ := poly_physical b c p e
  obtain ⟨t,ht⟩ := poly_comp (poly_pow u (poly_add poly_id (poly_const 2))) (poly_limit b d)
  let I : Breaker := ⟨b,d,c,p,e,f.program,l,t⟩
  obtain ⟨r,hr⟩ := dominates (loss_poly I)
  refine ⟨I,r,I.bounded,Frequency.transfer (project_lengths kind b d hb hd hc) ?_⟩
  filter_upwards [eventually_ge_atTop 19200002] with n hn
  rintro ⟨N,hN,hN',hgood⟩
  have hbig : 19200002 ≤ index b N :=
    hn.trans ((Nat.le_self_pow hd.ne' n).trans hN)
  have pad : f.pad n < index b N :=
    (hj n (by omega)).trans_le ((Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_succ j)).trans hN)
  have within : N ≤ physicalLimit b d n :=
    le_of_not_ge fun bad => (not_le.mpr hN') (le_index hb bad)
  have hbits : seedBits (index b N) N c e ≤ clock t n :=
    (Nat.le_add_left ..).trans ((hu N).trans
      ((Nat.pow_le_pow_left (Nat.add_le_add_right within 2) u).trans (ht n)))
  have success := half_success _ hbig (attempt_bound f pad (by omega) hgood)
  exact (guessed I f rfl (hl n) within hbits success).trans
    (Nat.mul_le_mul_right _ (hr n (by omega)).le)

/-- A guessed stage can be shorter than the supplied output. Reserve a
linear list traversal for *each* access, independently of the quality of
either guess. The header setup includes the physical bound and both labels. -/
def Breaker.fullWork (n : ℕ) (y : List Bool) (u : A.coins n) :=
  let m := physicalLimit A.b A.d n
  let k := clock A.bound n
  let N := choose u.1 (m+1)
  (A.work n N + 1)*(1+y.length) + 64*(A.d+A.b+1)*(m+k+n+1)^2

theorem all_guesses :
    ∃ h, ∀ n (y : Word (f.length n)) (u : A.coins n),
      A.fullWork n (List.ofFn y) u ≤ clock h n := by
  obtain ⟨e,he⟩ := A.bounded
  have clk (i : ℕ) := poly_pow i (poly_add poly_id (poly_const 2))
  have one := poly_const 1
  have m := poly_limit A.b A.d
  obtain ⟨h,hh⟩ := poly_add (poly_mul (poly_add (clk e) one) (poly_add one f.lengthBound))
    (poly_mul (poly_const (64*(A.d+A.b+1)))
      (poly_pow 2 (poly_add (poly_add (poly_add m (clk A.bound)) poly_id) one)))
  refine ⟨h,fun n y u => le_trans ?_ (hh n)⟩
  dsimp only [Breaker.fullWork]
  rw [List.length_ofFn]
  exact Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (he n _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))) _)) le_rfl

#print axioms all_guesses
#print axioms selector_to_inverter

#print axioms guessed
end Adjacent.FiniteMaps
