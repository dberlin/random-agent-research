module
public import Resources

/-! High-level bit-space semantics. A serial loop keeps one fixed frame
and the largest child workspace, not one frame or child result per iteration.
The value and the peak are defined by the same evaluation schedule. -/
@[expose] public section
namespace Oracle.PH.Schedule
open Word
noncomputable section

structure Job (α : Type) where
  value : α
  bits : ℕ

def fold {α β : Type} (init : α) (child : ℕ → Job β) (op : ℕ → α → β → α) : ℕ → α
  | 0 => init
  | r+1 => op r (fold init child op r) (child r).value

def peak {β : Type} (child : ℕ → Job β) : ℕ → ℕ
  | 0 => 0
  | r+1 => max (peak child r) (child r).bits

def serial {α β : Type} (frame : ℕ) (init : α) (child : ℕ → Job β)
    (op : ℕ → α → β → α) (r : ℕ) : Job α :=
  ⟨fold init child op r,frame + peak child r⟩

theorem peak_le {β : Type} (child : ℕ → Job β) (n b : ℕ)
    (h : ∀ i < n, (child i).bits ≤ b) : peak child n ≤ b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [peak]; exact max_le (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Serial evaluations share scratch, with the first result kept in frame. -/
def combine {α β γ : Type} (frame : ℕ) (f : α → β → γ) (x : Job α) (y : Job β) : Job γ :=
  ⟨f x.value y.value,frame + max x.bits y.bits⟩

/-- Modulus search: current monic candidate, both trial factors and
product; then modular evaluation: field point, coefficient, accumulator,
product and reduced remainder. Each polynomial product has ≤2u+1 bits.
The Horner index and current absolute address are kept separately. -/
def fieldScratch (u b : ℕ) :=
  max (3*(u+2)+(2*u+2)+4*(u+2)) (5*(u+1)+(2*u+2)+(b+1)+(u+1))

/-- Two p-bit stacks, PC, remaining time, instruction decoding (including
separate witness index and jump target) and re-used oracle workspace.
The arithmetic procedure for a
bottom gate uses two partial-sum integers and product/sum scratch. -/
def verifierScratch (t p code : ℕ) :=
  let ram := 2*(p+2)+2*(p+1)+6*(code+1)
  let arith := 8*((256*t)*(256*t+1)+3*t+4) + 4*((t+1)*(t+3)+2)
  max ram arith

/-- One frame per live block: p-bit witness, p+1 bit counter and accumulator. -/
def quantify (p : ℕ) (last : List ℕ → Job Bool) : ℕ → Bool → List ℕ → Job Bool
  | 0, _, bs => last bs
  | k+1, pol, bs => serial (2*p+2) (!pol) (fun i => quantify p last k (!pol) (bs ++ [i]))
      (fun _ b c => if pol then b || c else b && c) (2^p)

theorem quantify_eq (p : ℕ) (last : List ℕ → Job Bool) (k : ℕ) (pol : Bool) (bs : List ℕ) :
    (quantify p last k pol bs).value = blocks p (fun b => (last b).value) k pol bs := by
  induction k generalizing pol bs with
  | zero => rfl
  | succ k ih =>
    rw [quantify,blocks]
    unfold serial
    dsimp only
    generalize 2^p = n
    induction n with
    | zero => rfl
    | succ n hn => rw [fold,gate,hn,ih]

theorem quantify_space (p : ℕ) (last : List ℕ → Job Bool) (k : ℕ) (pol : Bool)
    (bs : List ℕ) (b : ℕ) (hl : ∀ l, (last l).bits ≤ b) :
    (quantify p last k pol bs).bits ≤ k*(2*p+2)+b := by
  induction k generalizing pol bs with
  | zero => simpa [quantify] using hl bs
  | succ k ih =>
    rw [quantify,Nat.succ_mul k,add_comm (k*_ : ℕ),add_assoc]
    exact Nat.add_le_add_left (peak_le _ _ _ (fun _ _ => ih _ _)) _

def solve (V : Machine) (k j : ℕ) (pol : Bool) (A : Tape) : Job Bool :=
  let p := clock V (tally j)
  let u := tally (j+1)
  quantify p (fun bs => ⟨verify V k (unary j) bs A,
    verifierScratch (tally j) p V.code + fieldScratch u (2^tally j)⟩) k pol []

theorem solve_eq (V : Machine) (k j : ℕ) (pol : Bool) (A : Tape) :
    (solve V k j pol A).value = answer V k pol A (unary j) := by
  simp only [solve,quantify_eq,answer,unary,List.length_replicate]

def leafCost (n : ℕ) := 8*((256*n)*(256*n+1)+3*n+4) + 4*((n+1)*(n+3)+2) +
  10*(n+2) + 12*(n+2)

theorem solve_space {n j k : ℕ} (V : Machine) (pol : Bool) (A : Tape)
    (ho : calendar.atTime j < n) (hk : k ≤ n) (hp : clock V (tally j) ≤ n) (hc : V.code ≤ n) :
    (solve V k j pol A).bits ≤ n*(2*n+2) + leafCost n := by
  obtain ⟨ht,hu,hb,_⟩ := open_size ho
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 256 ht.le)
    (Nat.succ_le_succ (Nat.mul_le_mul_left 256 ht.le))
  have h₂ := Nat.mul_le_mul (Nat.succ_le_succ ht.le) (Nat.add_le_add_right ht.le 3)
  apply le_trans (quantify_space _ _ _ _ _
    (verifierScratch (tally j) (clock V (tally j)) V.code + fieldScratch (tally (j+1)) (2^tally j))
    (fun _ => le_rfl))
  apply Nat.add_le_add (Nat.mul_le_mul hk (by omega))
  simp only [verifierScratch,fieldScratch,leafCost,Nat.succ_eq_add_one] at h₁ h₂ ⊢
  apply Nat.add_le_add <;> apply max_le <;> omega

def visit (a : Account) (j : ℕ) (A : Tape) (sign : Bool) : Job Bool :=
  if active a j then
    combine 2 (fun b c => b && (if sign = a.side then c else !c))
      (solve a.machine a.k j (!a.side) A) (solve positive a.k j true A)
  else ⟨false,0⟩

theorem visit_eq (a : Account) (j : ℕ) (A : Tape) (sign : Bool) :
    (visit a j A sign).value = play a j A sign := by
  by_cases h : active a j
  · cases e : a.side <;> cases sign <;> simp [visit,play,h,combine,solve_eq,selector,target,e]
  · simp [visit,play,h]

def observations (i j : ℕ) (w : Word) (sign : Bool) : Job ℕ :=
  let bits := seedBits j
  serial (2*(bits+1)) 0 (fun seed => visit (decode i) j (fresh Seed.source j w seed) sign)
    (fun _ c b => c + if b then 1 else 0) (2^bits)

theorem observations_eq (i j : ℕ) (w : Word) (sign : Bool) :
    (observations i j w sign).value = scanCount
      (fun seed => play (decode i) j (fresh Seed.source j w seed) sign) (2^seedBits j) 0 := by
  simp only [observations,serial,scan_eq,Nat.add_zero]
  generalize 2^seedBits j = n
  induction n with
  | zero => rfl
  | succ n ih => rw [fold,count,ih,visit_eq]

def obsCost (n : ℕ) := 2*(n^2+1) + (2 + (n*(2*n+2) + leafCost n))

theorem observations_space {n i j : ℕ} (w : Word) (sign : Bool)
    (ho : calendar.atTime j < n) (hi : i < n) :
    (observations i j w sign).bits ≤ obsCost n := by
  obtain ⟨ht,hu,_,hs⟩ := open_size ho
  obtain ⟨hk,_,hc⟩ := decode_size i
  unfold observations serial obsCost
  dsimp only
  apply Nat.add_le_add (by omega)
  apply peak_le
  intro s _
  dsimp only [visit]
  split
  · next ha =>
    have hp := (le_of_lt ha).trans hu
    have hq : clock positive (tally j) ≤ n := by
      simpa [positive,clock] using (clock_le (decode i).machine (tally j)).trans hp
    have h₂ := (clock_le positive (tally j)).trans hq
    exact Nat.add_le_add_left (max_le
      (solve_space _ _ _ ho (hk.trans_lt hi) hp (hc.trans hi.le))
      (solve_space _ _ _ ho (hk.trans_lt hi) hq (by change 2 ≤ n; omega))) _
  · exact Nat.zero_le _

/-- Each exact signed register has places(n) fractional and n+4 other
bits. A double-width scratch register is included in each arithmetic frame. -/
def reg (n : ℕ) := places n+n+4

def quoteAt (n i j : ℕ) (w : Word) : Job ℚ :=
  if i ≤ j then
    combine (4*reg n) (fun a b : ℕ => ((a:ℚ)/2^seedBits j - (b:ℚ)/2^seedBits j)/4)
      (observations i j w true) (observations i j w false)
  else ⟨0,0⟩

theorem quote_eq (n i j : ℕ) (w : Word) :
    (quoteAt n i j w).value = delay (forecast Seed.source) i j w := by
  by_cases h : i ≤ j <;> simp [quoteAt,combine,h,delay,forecast,observations_eq]

def bet (n i j : ℕ) (w : Word) : Job ℚ :=
  combine (4*reg n) (fun a b => (a-b)/2) (quoteAt n i j (push w true)) (quoteAt n i j (push w false))

def path (n i j : ℕ) : Word → Job ℚ
  | empty => ⟨1,0⟩
  | push w b =>
    if calendar.atTime j ≤ len w ∧ len w < calendar.atTime (j+1) then
      combine (6*reg n) (fun c s => update c s b) (path n i j w) (bet n i j w)
    else path n i j w

theorem path_eq (n i j : ℕ) (w : Word) :
    (path n i j w).value = (market calendar (delay (forecast Seed.source) i) j).factor w := by
  induction w with
  | empty => rfl
  | push w b ih =>
    rw [path,Stage.factor]
    split
    · next h => simp only [market,h,and_self,ite_true,combine,ih,bet,quote_eq,Stage.stake]
    · next h => simp only [market,h,ite_false,ih]

theorem path_space {n i j : ℕ} (w : Word) (ho : calendar.atTime j < n) (hi : i < n) :
    (path n i j w).bits ≤ len w*(6*reg n) + (8*reg n + obsCost n) := by
  have hq (x : Word) : (quoteAt n i j x).bits ≤ 4*reg n+obsCost n := by
    unfold quoteAt; split
    · exact Nat.add_le_add_left (max_le (observations_space _ _ ho hi) (observations_space _ _ ho hi)) _
    · exact Nat.zero_le _
  induction w with
  | empty => exact Nat.zero_le _
  | push w b ih =>
    rw [path,len,Nat.succ_mul (len w)]
    split
    · simp only [combine,bet]
      have hbet := max_le (hq (push w true)) (hq (push w false))
      have hb : 4*reg n + max (quoteAt n i j (push w true)).bits
          (quoteAt n i j (push w false)).bits ≤ len w*(6*reg n) + (8*reg n + obsCost n) := by omega
      exact (Nat.add_le_add_left (max_le ih hb) _).trans (by omega)
    · omega

def account (w : Word) (i : ℕ) : Job ℚ :=
  let n := len w
  serial (4*reg n) 1 (fun j => if opened n j then path n i j w else ⟨1,0⟩)
    (fun _ a b => a*b) n

theorem account_eq (w : Word) (i : ℕ) : (account w i).value = pricedBook Seed.source w i (len w) := by
  suffices h : ∀ r, fold 1 (fun j => if opened (len w) j then path (len w) i j w else ⟨1,0⟩)
      (fun _ a b => a*b) r = pricedBook Seed.source w i r from h _
  intro r
  induction r with
  | zero => rfl
  | succ r ih => rw [fold,pricedBook,ih]; split <;> simp [path_eq]

/-- Input buffer, account code, capped calendar and clock temporaries. -/
def controls (n : ℕ) := n+8*(n+2)+4*((n+2)*(n+3)+2)

def run (w : Word) : Job ℚ :=
  let n := len w
  serial (controls n+6*reg n) 1 (account w)
    (fun i a b => a-reserve (i+1)+reserve (i+1)*b) n

theorem exact (w : Word) : (run w).value = single w := by
  suffices h : ∀ r, fold 1 (account w) (fun i a b => a-reserve (i+1)+reserve (i+1)*b) r =
      pricedPool Seed.source w r from h _
  intro r
  induction r with
  | zero => rfl
  | succ r ih => rw [fold,pricedPool,ih,account_eq]

def polynomial (n : ℕ) := controls n + 6*reg n +
  (4*reg n + (n*(6*reg n) + (8*reg n + obsCost n)))

theorem space (w : Word) : (run w).bits ≤ polynomial (len w) := by
  unfold run serial polynomial
  dsimp only
  apply Nat.add_le_add_left
  apply peak_le
  intro i hi
  unfold account serial
  dsimp only
  apply Nat.add_le_add_left
  apply peak_le
  intro j _
  split
  · next h => exact path_space w ((opened_spec _ _).mp h) hi
  · exact Nat.zero_le _

theorem polynomial_bound (n : ℕ) : polynomial n ≤ 1000000*(n+2)^4 := by
  unfold polynomial controls reg obsCost leafCost places width
  nlinarith [show 0 ≤ n^4 by positivity,show 0 ≤ n^3 by positivity]

/-- Finite partial products and finite partial pools are held on the
same fractional grid as the final output, not on a product of the grids
of every seed visited. -/
def FitsRegister (n : ℕ) (x : ℚ) := Grid (places n) x ∧ 0 < x ∧ x ≤ 2^n

theorem factor_precision (w : Word) (i j : ℕ) :
    Grid (width (len w)) (path (len w) i j w).value := by
  rw [path_eq]
  by_cases h : len w ≤ calendar.atTime j
  · rw [Stage.idle _ _ h]; exact Grid.one _
  · have hq : Fits calendar (forecast Seed.source) := by
      rw [forecast_eq]
      exact desk_fits _ (fun _ _ => le_rfl)
    have h' (x) : Grid ((calendar.atTime j+1)^2+2)
        ((market calendar (delay (forecast Seed.source) i) j).estimate x) := by
      simp only [market,delay]
      split; exact hq _ _ _; exact Grid.zero _
    apply (factor_grid _ _ h' w).pad
    have := Nat.pow_le_pow_left (show calendar.atTime j+1 ≤ len w+1 by omega) 2
    unfold width; omega

theorem book_register (w : Word) (i j : ℕ) (hj : j ≤ len w) :
    FitsRegister (len w) (pricedBook Seed.source w i j) := by
  have aux (r : ℕ) : Grid (r*width (len w)) (pricedBook Seed.source w i r) ∧
      pricedBook Seed.source w i r ≤ 2^r := by
    induction r with
    | zero => exact ⟨Grid.one _,by simp [pricedBook]⟩
    | succ r ih =>
      have hp : 0 < pricedBook Seed.source w i r := by rw [pricedBook_eq]; exact book_pos ..
      have h := (market calendar (delay (forecast Seed.source) i) r).safe_factor w
      have hf := factor_precision w i r
      rw [path_eq] at hf
      rw [pricedBook,Nat.succ_mul r,pow_succ]
      split
      · exact ⟨ih.1.mul hf,mul_le_mul ih.2 (by linarith [h.2]) (by linarith [h.1]) (by positivity)⟩
      · exact ⟨ih.1.pad (by omega),by linarith [ih.2]⟩
  have he : j*width (len w) ≤ places (len w) :=
    (Nat.mul_le_mul_right _ hj).trans (Nat.le_add_right _ _)
  exact ⟨(aux j).1.pad he,by rw [pricedBook_eq]; exact book_pos ..,
    (aux j).2.trans (pow_le_pow_right₀ (by norm_num) hj)⟩

theorem pool_register (w : Word) (i : ℕ) (hi : i ≤ len w) :
    FitsRegister (len w) (pricedPool Seed.source w i) := by
  let D := forecast Seed.source
  have hf : Fits calendar D := by
    unfold D; rw [forecast_eq]; exact desk_fits _ (fun _ _ => le_rfl)
  have hg (r : ℕ) : Grid (len w*width (len w)+r) (pool calendar D r w) := by
    induction r with
    | zero => exact Grid.one _
    | succ r ih =>
      rw [pool,mul_comm (reserve _)]
      exact ((ih.pad (by omega)).sub ((Grid.weight _).pad (by omega))).add
        ((cash_grid _ _ hf r w).mul (Grid.weight _))
  have hp (x : Word) := (reserve_pos i).trans_le (pool_lower calendar D x i)
  have hu (x : Word) : pool calendar D i x ≤ 2^len x := by
    induction x with
    | empty =>
      change pool calendar D i empty ≤ 2^0
      clear hp
      induction i with
      | zero => simp [pool]
      | succ i ih =>
        rw [pool,dormant _ _ _ _ (Nat.zero_le _),mul_one,sub_add_cancel]
        exact ih (by omega)
    | push x b ih =>
      rw [len,pow_succ]
      cases b <;> linarith [pool_fair calendar D i x,hp (push x true),hp (push x false)]
  rw [pricedPool_eq]
  exact ⟨(hg i).pad (by unfold places; omega),hp w,hu w⟩

open Polynomial

/-- Descend through the digits of the polynomial seed, keeping only
one reduced field accumulator. -/
def horner {F : Type} [Field F] (p : F[X]) (x : F) : ℕ → F → F
  | 0, z => z
  | r+1, z => horner p x r (p.coeff r + x*z)

theorem horner_eval {F : Type} [Field F] {B : ℕ} (hB : 0 < B)
    (p : degreeLT F B) (x : F) : horner p.val x B 0 = eval x p.val := by
  have aux (r : ℕ) (z : F) : horner p.val x r z =
      (∑ j ∈ Finset.range r, p.val.coeff j * x^j) + z*x^r := by
    induction r generalizing z with
    | zero => simp [horner]
    | succ r ih => rw [horner,ih,Finset.sum_range_succ,pow_succ]; ring
  have hd : p.val.natDegree < B := by
    by_cases h : p.val = 0
    · simpa [h] using hB
    · exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property)
  rw [aux,zero_mul,add_zero,eval_eq_sum_range' hd]

theorem seed_loop {F : Type} [Field F] {u B : ℕ} (e : F ≃ Fin (2^u)) (hB : 0 < B)
    (i : Fin (2^(B*u))) (q : ℕ) :
    Seed.generator e B i q = Seed.label e
      (horner ((Seed.radix e B).symm i).val (Seed.index e q) B 0) := by
  rw [Seed.gen_fin,horner_eval hB]

/-- Covers trial products and every unreduced Horner product plus a
coefficient. All reductions use the very modulus selected by the search. -/
theorem field_registers (u : ℕ) (hu : u ≠ 0) (x y z : (ZMod 2)[X])
    (hx : x.natDegree ≤ u) (hy : y.natDegree ≤ u) (hz : z.natDegree ≤ u) :
    (x*y+z).natDegree ≤ 2*u ∧
    ((x*y+z) %ₘ (Seed.candidate u (Seed.first u hu))).degree < ↑u := by
  have h := Seed.first_spec u hu
  constructor
  · apply (natDegree_add_le ..).trans
    apply max_le
    · exact natDegree_mul_le.trans (by omega)
    · omega
  · have h' := degree_modByMonic_lt (x*y+z) h.2.1
    rwa [degree_eq_natDegree h.2.1.ne_zero,h.2.2.1] at h'

/-- Resource certificate for this specific uniform evaluation algorithm.
The cost model uses serial loop frames, binary polynomial arithmetic and
fixed-width dyadic registers. It is not a small-step compiler theorem. -/
structure PolynomialEvaluation (M : Price) : Prop where
  computes : ∀ w, (run w).value = M w
  decoded : ∀ code pc, (fetch pc code).unpair.2.unpair.1 ≤ code ∧
    (fetch pc code).unpair.2.unpair.2 ≤ code
  field : ∀ u (hu : u ≠ 0) (x y z : (ZMod 2)[X]), x.natDegree ≤ u → y.natDegree ≤ u →
    z.natDegree ≤ u → (x*y+z).natDegree ≤ 2*u ∧
    ((x*y+z) %ₘ (Seed.candidate u (Seed.first u hu))).degree < ↑u
  seed : ∀ {F : Type} [Field F] {u B : ℕ} (e : F ≃ Fin (2^u)), 0 < B →
    ∀ (i : Fin (2^(B*u))) (q : ℕ), Seed.generator e B i q = Seed.label e
      (horner ((Seed.radix e B).symm i).val (Seed.index e q) B 0)
  allocation : ∀ {w : Word} {i j : ℕ}, i < len w → opened (len w) j = true →
    let n := len w
    let a := decode i
    let p := clock a.machine (tally j)
    a.k ≤ n ∧ a.machine.code ≤ n ∧ p ≤ 2^((n+2)*n) ∧ tally (j+1) ≤ n ∧
    seedBits j ≤ n^2 ∧ (active a j → p < n ∧ a.k*p ≤ n^2) ∧
    (∀ r ≤ 256*n, (logSum r).1 ≤ 2^((256*n)*(256*n+1)) ∧
      (logSum r).2 ≤ 2^((256*n)*(256*n+1)))
  peakBits : ∀ w, (run w).bits ≤ 1000000*(len w+2)^4
  modulus : ∀ u (hu : u ≠ 0), Seed.first u hu < 2^(u+1) ∧
    Seed.passes u (Seed.first u hu) = true ∧ ∀ i < Seed.first u hu, Seed.passes u i = false
  counters : ∀ {w : Word} {j : ℕ}, opened (len w) j = true →
    ∀ f r, r ≤ 2^seedBits j → count f r ≤ 2^((len w)^2)
  factor : ∀ w i j, Grid (width (len w)) (path (len w) i j w).value
  product : ∀ w i j, j ≤ len w → FitsRegister (len w) (pricedBook Seed.source w i j)
  pool : ∀ w i, i ≤ len w → FitsRegister (len w) (pricedPool Seed.source w i)

theorem evaluation : PolynomialEvaluation single where
  computes := exact
  decoded := witness_fields
  field := field_registers
  seed := seed_loop
  allocation := by
    intro w i j hi hj
    obtain ⟨hk,hc,hp,hu,hb,ha,_,hr⟩ := live hi hj
    exact ⟨hk,hc,hp,hu,hb,ha,hr⟩
  peakBits w := (space w).trans (polynomial_bound _)
  modulus := Seed.first_bounded
  counters := by
    intro w j h f r hr
    have hb := (open_size ((opened_spec _ _).mp h)).2.2.2
    exact (count_bound f r).trans (hr.trans (Nat.pow_le_pow_right (by decide) hb))
  factor := factor_precision
  product := book_register
  pool := pool_register

#print axioms evaluation
#print axioms exact
#print axioms space
#print axioms polynomial_bound
end
end Oracle.PH.Schedule
