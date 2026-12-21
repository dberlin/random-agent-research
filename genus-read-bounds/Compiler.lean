import Mathlib
import Circuit

/-!
# From planar segments to at most `g + 1` products (P2-Proof §1, "Literal reads and cuts")
-/

namespace GenusReadBounds

/-- One overwrite register: `keep` leaves the stored bit unchanged, `set b` overwrites it.
The product `a * b` is "first `a`, then `b`". -/
inductive OW : Type
  | keep
  | set (b : Bool)
  deriving DecidableEq, Fintype

instance : Monoid OW where
  mul a b := match b with
    | .keep => a
    | .set v => .set v
  one := .keep
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

/-- The monoid used by the compiled programs: the planar simulator's monoid together with `w`
overwrite registers (the "scratch" bits holding the literals of a terminal row). -/
abbrev CompMonoid {w : ℕ} (S : PlanarSimulator w) : Type := S.P × (Fin w → OW)

/-! ## Overwrite registers -/

/-- Every overwrite register is idempotent. -/
theorem OW.mul_idem (a : OW) : a * a = a := by
  cases a <;> rfl

/-- The bit held by a register that was loaded (`false` if it was never written). -/
def OW.bit : OW → Bool
  | .keep => false
  | .set b => b

/-- The pair `(1, mulSingle i keep)` is the identity. -/
theorem mk_mulSingle_keep (P : Type) [Monoid P] {w : ℕ} (i : Fin w) :
    ((1 : P), (Pi.mulSingle i OW.keep : Fin w → OW)) = 1 := by
  have h : (Pi.mulSingle i OW.keep : Fin w → OW) = 1 := Pi.mulSingle_one i
  exact congrArg (fun u : Fin w → OW => ((1 : P), u)) h

/-- An ordered product of single-register loads: the registers in the list are loaded, the
others are untouched. -/
theorem prod_load {w : ℕ} (P : Type) [Monoid P] (f : Fin w → OW)
    (g : Fin w → P × (Fin w → OW))
    (hg : ∀ i, g i = ((1 : P), (Pi.mulSingle i (f i) : Fin w → OW))) (l : List (Fin w)) :
    (l.map g).prod = ((1 : P), fun k => if k ∈ l then f k else 1) := by
  induction l with
  | nil =>
    refine Prod.ext rfl (funext fun k => ?_)
    simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, hg, Prod.mk_mul_mk, mul_one]
    refine Prod.ext rfl (funext fun k => ?_)
    show (Pi.mulSingle i (f i) : Fin w → OW) k * (if k ∈ l then f k else 1) =
      if k ∈ i :: l then f k else 1
    by_cases hk : k = i
    · rw [hk, Pi.mulSingle_eq_same]
      by_cases hl : i ∈ l
      · simp [hl, OW.mul_idem]
      · simp [hl]
    · rw [Pi.mulSingle_eq_of_ne hk, one_mul]
      simp [hk]

/-! ## Lists and finite families -/

/-- A list of values of a function along a list, as an `ofFn`. -/
theorem ofFn_getElem_map {α β : Type} (l : List α) (f : α → β) :
    List.ofFn (fun σ : Fin l.length => f l[σ.1]) = l.map f := by
  have h := List.map_ofFn (f := fun i : Fin l.length => l[i.1]) (g := f)
  rw [List.ofFn_getElem] at h
  exact h.symm

/-- Decoder of a single product. -/
def decOne {α β : Type} (f : α → β → β) : List α → β → β
  | [], q => q
  | m :: _, q => f m q

/-- Decoder of a first product followed by the decoder of the remaining ones. -/
def decCons {α β : Type} (f : α → β → β) (g : List α → β → β) : List α → β → β
  | [], q => q
  | m :: ms, q => g ms (f m q)

/-! ## Programs: concatenation and lifting to a product monoid -/

namespace Instr

variable {Γ : Type} {n : ℕ} {P : Type}

/-- Embed an instruction over `P` into `P × Q` (second coordinate `1`). -/
def lift (Q : Type) [Monoid Q] : Instr Γ n P → Instr Γ n (P × Q)
  | const m => const (m, 1)
  | read j f => read j (fun a => (f a, 1))

theorem lift_val (Q : Type) [Monoid Q] (I : Instr Γ n P) (x : Fin n → Γ) :
    (I.lift Q).val x = (I.val x, 1) := by
  cases I <;> rfl

theorem lift_letter (Q : Type) [Monoid Q] (I : Instr Γ n P) :
    (I.lift Q).letter = I.letter := by
  cases I <;> rfl

end Instr

namespace Program

variable {Γ : Type} {n : ℕ} {M : Type}

theorem eval_nil [Monoid M] (x : Fin n → Γ) :
    Program.eval ([] : Program Γ n M) x = 1 := rfl

theorem eval_cons [Monoid M] (I : Instr Γ n M) (π : Program Γ n M) (x : Fin n → Γ) :
    Program.eval (I :: π) x = I.val x * Program.eval π x := rfl

theorem eval_append [Monoid M] (π₁ π₂ : Program Γ n M) (x : Fin n → Γ) :
    Program.eval (π₁ ++ π₂) x = Program.eval π₁ x * Program.eval π₂ x := by
  induction π₁ with
  | nil => rw [List.nil_append, eval_nil, one_mul]
  | cons I π ih => rw [List.cons_append, eval_cons, ih, eval_cons, mul_assoc]

theorem reads_append (π₁ π₂ : Program Γ n M) (j : Fin n) :
    Program.reads (π₁ ++ π₂) j = Program.reads π₁ j + Program.reads π₂ j := by
  unfold Program.reads
  exact List.countP_append

theorem eval_flatMap [Monoid M] {ι : Type} (l : List ι) (f : ι → Program Γ n M)
    (x : Fin n → Γ) :
    Program.eval (l.flatMap f) x = (l.map (fun i => Program.eval (f i) x)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.prod_cons]

theorem reads_flatMap {ι : Type} (l : List ι) (f : ι → Program Γ n M) (j : Fin n) :
    Program.reads (l.flatMap f) j = (l.map (fun i => Program.reads (f i) j)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, reads_append, ih, List.map_cons, List.sum_cons]

/-- Embed a program over `M` into `M × Q` (second coordinate `1`). -/
def lift (Q : Type) [Monoid Q] (π : Program Γ n M) : Program Γ n (M × Q) :=
  π.map (Instr.lift Q)

theorem lift_eval [Monoid M] (Q : Type) [Monoid Q] (π : Program Γ n M) (x : Fin n → Γ) :
    Program.eval (Program.lift Q π) x = (Program.eval π x, 1) := by
  induction π with
  | nil => rfl
  | cons I π ih =>
    have h : Program.eval (Program.lift Q (I :: π)) x =
        (I.lift Q).val x * Program.eval (Program.lift Q π) x := rfl
    rw [h, ih, Instr.lift_val, eval_cons, Prod.mk_mul_mk, mul_one]

theorem lift_reads (Q : Type) [Monoid Q] (π : Program Γ n M) (j : Fin n) :
    Program.reads (Program.lift Q π) j = Program.reads π j := by
  induction π with
  | nil => rfl
  | cons I π ih =>
    have h1 : Program.reads (Program.lift Q (I :: π)) j =
        Program.reads [I.lift Q] j + Program.reads (Program.lift Q π) j :=
      reads_append [I.lift Q] (Program.lift Q π) j
    have h2 : Program.reads (I :: π) j = Program.reads [I] j + Program.reads π j :=
      reads_append [I] π j
    have h3 : Program.reads [I.lift Q] j = Program.reads [I] j := by
      unfold Program.reads
      rw [List.countP_singleton, List.countP_singleton, Instr.lift_letter]
    rw [h1, h2, h3, ih]

end Program

/-! ## Rows: literal loads and the row decoder -/

namespace Gate

variable {Γ : Type} {n w : ℕ}

/-- What a gate writes into its scratch register: a literal writes its value, every other
gate writes nothing. -/
def litVal (x : Fin n → Γ) : Gate Γ n w → OW
  | const _ => OW.keep
  | lit j t => OW.set (t (x j))
  | and _ => OW.keep
  | or _ => OW.keep

/-- Value of a gate from the previous row and the content of its scratch register. -/
def dec (prev : Row w) (u : OW) : Gate Γ n w → Bool
  | const b => b
  | lit _ _ => u.bit
  | and T => decide (∀ i ∈ T, prev i = true)
  | or T => decide (∃ i ∈ T, prev i = true)

theorem dec_litVal (x : Fin n → Γ) (prev : Row w) (g : Gate Γ n w) :
    g.dec prev (g.litVal x) = g.eval x prev := by
  cases g <;> rfl

/-- The instructions loading the scratch register `i` of a gate: one read for a literal,
nothing otherwise. -/
def loadProg (P : Type) [Monoid P] (i : Fin w) : Gate Γ n w → Program Γ n (P × (Fin w → OW))
  | const _ => []
  | lit j t => [Instr.read j (fun a => ((1 : P), (Pi.mulSingle i (OW.set (t a)) : Fin w → OW)))]
  | and _ => []
  | or _ => []

theorem loadProg_eval (P : Type) [Monoid P] (i : Fin w) (g : Gate Γ n w) (x : Fin n → Γ) :
    Program.eval (g.loadProg P i) x =
      ((1 : P), (Pi.mulSingle i (g.litVal x) : Fin w → OW)) := by
  cases g with
  | const b => exact (mk_mulSingle_keep P i).symm
  | lit j t =>
    have h : Program.eval (loadProg P i (lit j t : Gate Γ n w)) x =
        ((1 : P), (Pi.mulSingle i (OW.set (t (x j))) : Fin w → OW)) * 1 := rfl
    exact h.trans (mul_one _)
  | and T => exact (mk_mulSingle_keep P i).symm
  | or T => exact (mk_mulSingle_keep P i).symm

theorem loadProg_reads (P : Type) [Monoid P] (i : Fin w) (g : Gate Γ n w) (j : Fin n) :
    Program.reads (g.loadProg P i) j = if g.letter = some j then 1 else 0 := by
  cases g with
  | const b => rfl
  | lit j' t =>
    by_cases h : j' = j
    · simp [loadProg, Program.reads, Instr.letter, Gate.letter, h]
    · simp [loadProg, Program.reads, Instr.letter, Gate.letter, h]
  | and T => rfl
  | or T => rfl

end Gate

namespace LCircuit

variable {Γ : Type} {n w : ℕ}

theorem run_succ (C : LCircuit Γ n w) (x : Fin n → Γ) (a len : ℕ) (q : Row w) :
    C.run x a (len + 1) q = C.step x (a + len) (C.run x a len q) := rfl

theorem run_len_zero (C : LCircuit Γ n w) (x : Fin n → Γ) (a k : ℕ) (hk : k = 0) (q : Row w) :
    C.run x a k q = q := by
  subst hk
  rfl

theorem run_len_one (C : LCircuit Γ n w) (x : Fin n → Γ) (a k : ℕ) (hk : k = 1) (q : Row w) :
    C.run x a k q = C.step x a q := by
  subst hk
  rfl

/-- Evaluating `l₁ + l₂` rows is evaluating `l₁` rows and then `l₂` rows. -/
theorem run_add (C : LCircuit Γ n w) (x : Fin n → Γ) (a l₁ l₂ : ℕ) (q : Row w) :
    C.run x a (l₁ + l₂) q = C.run x (a + l₁) l₂ (C.run x a l₁ q) := by
  induction l₂ with
  | zero => rfl
  | succ l ih =>
    rw [← Nat.add_assoc l₁ l 1, run_succ, run_succ, ih, Nat.add_assoc a l₁ l]

end LCircuit

section Rows

variable {n w : ℕ}

/-- The literal loads of row `r` (the "terminal read buffer"): one read per literal of the
row, writing the value of the literal into the scratch register of its slot. -/
def rowProg (S : PlanarSimulator w) (C : LCircuit A5 n w) (r : ℕ) :
    Program A5 n (CompMonoid S) :=
  (List.finRange w).flatMap (fun i => (C.gate r i).loadProg S.P i)

/-- Row `r` from the previous row and the scratch registers. -/
def rowDec {Γ : Type} (C : LCircuit Γ n w) (r : ℕ) (prev : Row w) (u : Fin w → OW) : Row w :=
  fun i => (C.gate r i).dec prev (u i)

theorem rowDec_step {Γ : Type} (C : LCircuit Γ n w) (x : Fin n → Γ) (r : ℕ) (prev : Row w) :
    rowDec C r prev (fun k => (C.gate r k).litVal x) = C.step x r prev :=
  funext fun i => Gate.dec_litVal x prev (C.gate r i)

theorem rowProg_eval (S : PlanarSimulator w) (C : LCircuit A5 n w) (r : ℕ) (x : Fin n → A5) :
    Program.eval (rowProg S C r) x = ((1 : S.P), fun k => (C.gate r k).litVal x) := by
  unfold rowProg
  rw [Program.eval_flatMap]
  exact (prod_load S.P (fun i => (C.gate r i).litVal x)
    (fun i => Program.eval ((C.gate r i).loadProg S.P i) x)
    (fun i => Gate.loadProg_eval S.P i (C.gate r i) x) (List.finRange w)).trans
    (by simp [List.mem_finRange])

theorem rowProg_reads (S : PlanarSimulator w) (C : LCircuit A5 n w) (r : ℕ) (j : Fin n) :
    Program.reads (rowProg S C r) j =
      (Finset.univ.filter fun i : Fin w => (C.gate r i).letter = some j).card := by
  unfold rowProg
  rw [Program.reads_flatMap, Finset.card_filter]
  exact (Fin.sum_univ_def
    (fun i : Fin w => Program.reads ((C.gate r i).loadProg S.P i) j)).symm.trans
    (Finset.sum_congr rfl (fun i _ => Gate.loadProg_reads S.P i (C.gate r i) j))

/-! ## One piece: a planar prefix followed by one terminal row -/

/-- The rows `a, …, e` are computed by one program provided the rows `a, …, e-1` are planar:
the planar simulation of the prefix followed by the literal loads of row `e`. -/
theorem piece (S : PlanarSimulator w) (C : LCircuit A5 n w) (a e : ℕ) (hae : a ≤ e)
    (h0 : a < e → C.segGenus a e = 0) :
    ∃ (π : Program A5 n (CompMonoid S)) (τ : CompMonoid S → Row w → Row w),
      (∀ j : Fin n, Program.reads π j = C.litsSeg a (e + 1) j) ∧
      ∀ (x : Fin n → A5) (q : Row w), τ (Program.eval π x) q = C.run x a (e + 1 - a) q := by
  have hsplit : ∀ j : Fin n,
      C.litsSeg a (e + 1) j = C.litsSeg a e j + Program.reads (rowProg S C e) j := by
    intro j
    rw [rowProg_reads]
    exact Finset.sum_Ico_succ_top hae
      (fun r => (Finset.univ.filter fun i : Fin w => (C.gate r i).letter = some j).card)
  rcases Nat.lt_or_eq_of_le hae with hlt | heq
  · obtain ⟨π, δ, hr, he⟩ := S.sim C a e hlt (h0 hlt)
    refine ⟨(Program.lift (Fin w → OW) π ++ rowProg S C e : Program A5 n (CompMonoid S)),
      fun m q => rowDec C e (δ m.1 q) m.2, ?_, ?_⟩
    · intro j
      rw [Program.reads_append, Program.lift_reads, hr, hsplit]
    · intro x q
      have h1 : e + 1 - a = e - a + 1 := by omega
      have h2 : a + (e - a) = e := by omega
      simp only [Program.eval_append, Program.lift_eval, rowProg_eval, Prod.mk_mul_mk, mul_one,
        one_mul]
      rw [rowDec_step, he, h1, LCircuit.run_succ, h2]
  · refine ⟨rowProg S C e, fun m q => rowDec C e q m.2, ?_, ?_⟩
    · intro j
      rw [hsplit, heq]
      simp [LCircuit.litsSeg]
    · intro x q
      simp only [rowProg_eval]
      rw [rowDec_step, C.run_len_one x a (e + 1 - a) (by omega) q, heq]

/-! ## The greedy cut -/

/-- The first row at which the genus of the segment starting at `a` becomes positive. -/
theorem exists_first_bad (C : LCircuit A5 n w) (a D : ℕ) (hlt : a < D)
    (hg : C.segGenus a D ≠ 0) :
    ∃ e, a ≤ e ∧ e + 1 ≤ D ∧ C.segGenus a (e + 1) ≠ 0 ∧ (a < e → C.segGenus a e = 0) := by
  classical
  have hex : ∃ e, a < e ∧ e ≤ D ∧ C.segGenus a e ≠ 0 := ⟨D, hlt, le_rfl, hg⟩
  obtain ⟨e, ⟨hae, heD, hge⟩, hmin⟩ : ∃ e, (a < e ∧ e ≤ D ∧ C.segGenus a e ≠ 0) ∧
      ∀ e', e' < e → ¬ (a < e' ∧ e' ≤ D ∧ C.segGenus a e' ≠ 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun e' h => Nat.find_min hex h⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  refine ⟨e', by omega, heD, hge, fun h => ?_⟩
  by_contra hne
  exact hmin e' (Nat.lt_add_one e') ⟨h, by omega, hne⟩

/-- The empty decomposition of the empty segment. -/
theorem greedy_base (S : PlanarSimulator w) (C : LCircuit A5 n w) (D : ℕ) :
    ∃ (wit : List (ℕ × ℕ)) (progs : List (Program A5 n (CompMonoid S)))
      (Δ : List (CompMonoid S) → Row w → Row w),
      progs.length ≤ wit.length + 1 ∧
      (∀ p ∈ wit, D ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D ∧ 1 ≤ C.segGenus p.1 p.2) ∧
      wit.Pairwise (fun u v => u.2 ≤ v.1) ∧
      (∀ j : Fin n, (progs.map (fun π => Program.reads π j)).sum = C.litsSeg D D j) ∧
      ∀ (x : Fin n → A5) (q : Row w),
        Δ (progs.map (fun π => Program.eval π x)) q = C.run x D (D - D) q := by
  refine ⟨[], [], fun _ q => q, by simp, by simp, List.Pairwise.nil, ?_, ?_⟩
  · intro j
    simp [LCircuit.litsSeg]
  · intro x q
    exact (C.run_len_zero x D (D - D) (Nat.sub_self D) q).symm

/-- **Greedy decomposition.**  The rows `a, …, D-1` are computed by a list of programs, one
more than the number of pairwise disjoint row intervals of positive genus found on the way. -/
theorem greedy (S : PlanarSimulator w) (C : LCircuit A5 n w) (D : ℕ) :
    ∀ (k a : ℕ), a ≤ D → D - a ≤ k →
      ∃ (wit : List (ℕ × ℕ)) (progs : List (Program A5 n (CompMonoid S)))
        (Δ : List (CompMonoid S) → Row w → Row w),
        progs.length ≤ wit.length + 1 ∧
        (∀ p ∈ wit, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D ∧ 1 ≤ C.segGenus p.1 p.2) ∧
        wit.Pairwise (fun u v => u.2 ≤ v.1) ∧
        (∀ j : Fin n, (progs.map (fun π => Program.reads π j)).sum = C.litsSeg a D j) ∧
        ∀ (x : Fin n → A5) (q : Row w),
          Δ (progs.map (fun π => Program.eval π x)) q = C.run x a (D - a) q := by
  intro k
  induction k with
  | zero =>
    intro a haD hk
    have haD' : a = D := by omega
    rw [haD']
    exact greedy_base S C D
  | succ k ih =>
    intro a haD hk
    by_cases hlt : a < D
    · by_cases hg : C.segGenus a D = 0
      · -- planar remainder: one program
        obtain ⟨π, δ, hr, he⟩ := S.sim C a D hlt hg
        refine ⟨[], [Program.lift (Fin w → OW) π], decOne (fun m q => δ m.1 q),
          by simp, by simp, List.Pairwise.nil, ?_, ?_⟩
        · intro j
          show Program.reads (Program.lift (Fin w → OW) π) j + 0 = _
          rw [Nat.add_zero, Program.lift_reads, hr]
        · intro x q
          have h := Program.lift_eval (Fin w → OW) π x
          show δ (Program.eval (Program.lift (Fin w → OW) π) x).1 q = _
          rw [h]
          exact he x q
      · -- cut after the first row `e` at which the genus becomes positive
        obtain ⟨e, hae, heD, hge, h0⟩ := exists_first_bad C a D hlt hg
        obtain ⟨π, τ, hr, he⟩ := piece S C a e hae h0
        obtain ⟨wit, progs, Δ, hlen, hwit, hpw, hreads, heval⟩ := ih (e + 1) heD (by omega)
        refine ⟨(a, e + 1) :: wit, π :: progs, decCons τ Δ, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro p hp
          rcases List.mem_cons.1 hp with hp | hp
          · rw [hp]
            exact ⟨le_rfl, Nat.lt_add_one_of_le hae, heD, Nat.pos_of_ne_zero hge⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hwit p hp
            exact ⟨by omega, h2, h3, h4⟩
        · exact List.pairwise_cons.2 ⟨fun p hp => (hwit p hp).1, hpw⟩
        · intro j
          rw [List.map_cons, List.sum_cons, hr, hreads]
          unfold LCircuit.litsSeg
          exact Finset.sum_Ico_consecutive _ (Nat.le_succ_of_le hae) heD
        · intro x q
          show Δ (progs.map (fun π => Program.eval π x)) (τ (Program.eval π x) q) = _
          have h1 : D - a = (e + 1 - a) + (D - (e + 1)) := by omega
          have h2 : a + (e + 1 - a) = e + 1 := by omega
          rw [heval, he, h1, C.run_add x a (e + 1 - a) (D - (e + 1)) q, h2]
    · have haD' : a = D := by omega
      rw [haD']
      exact greedy_base S C D

/-! ## Counting the cuts with the topological hypothesis -/

/-- Pairwise disjoint row intervals of positive genus: there are at most `genus` of them. -/
theorem wit_count (hT : GenusSuperadditive) (C : LCircuit A5 n w) (D : ℕ) (hD : D ≤ C.depth)
    (wit : List (ℕ × ℕ))
    (hwit : ∀ p ∈ wit, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D ∧ 1 ≤ C.segGenus p.1 p.2)
    (hpw : wit.Pairwise (fun u v => u.2 ≤ v.1)) : wit.length ≤ C.genus := by
  have hsub : ∀ i : Fin wit.length,
      LCircuit.rows w wit[i.1].1 wit[i.1].2 ⊆ LCircuit.rows w 0 C.depth := by
    intro i v hv
    have h := hwit _ (List.getElem_mem i.2)
    simp only [LCircuit.rows, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
      and_true] at hv ⊢
    omega
  have key : ∀ i j : Fin wit.length, i.1 < j.1 →
      Disjoint (LCircuit.rows w wit[i.1].1 wit[i.1].2)
        (LCircuit.rows w wit[j.1].1 wit[j.1].2) := by
    intro i j hij
    have h : wit[i.1].2 ≤ wit[j.1].1 := List.pairwise_iff_getElem.1 hpw i.1 j.1 i.2 j.2 hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [LCircuit.rows, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
      and_true] at hv hv'
    omega
  have hdisj : ∀ i j : Fin wit.length, i ≠ j →
      Disjoint (LCircuit.rows w wit[i.1].1 wit[i.1].2)
        (LCircuit.rows w wit[j.1].1 wit[j.1].2) := by
    intro i j hij
    rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hsum := hT (ℕ × Fin w) C.graph (LCircuit.rows w 0 C.depth) wit.length
    (fun i => LCircuit.rows w wit[i.1].1 wit[i.1].2) hsub hdisj
  have h1 : ∀ i : Fin wit.length,
      1 ≤ genusOn C.graph (↑(LCircuit.rows w wit[i.1].1 wit[i.1].2) : Set (ℕ × Fin w)) :=
    fun i => (hwit _ (List.getElem_mem i.2)).2.2.2
  have h2 : ∑ i : Fin wit.length, 1 ≤ ∑ i : Fin wit.length,
      genusOn C.graph (↑(LCircuit.rows w wit[i.1].1 wit[i.1].2) : Set (ℕ × Fin w)) :=
    Finset.sum_le_sum (fun i _ => h1 i)
  calc wit.length = ∑ i : Fin wit.length, 1 := by simp
    _ ≤ C.genus := h2.trans hsum

end Rows

/-- **Compiler** (P2-Proof §1, "Literal reads and cuts", given the two assumed facts).
The first `D` rows of a width-`w` layered circuit of orientable genus `g` are computed by
`s ≤ g + 1` programs over the one fixed monoid `CompMonoid S` (which has only solvable
subgroups) followed by a fixed decoder, and the programs together read every input letter
exactly as often as it is tested by a literal in those rows. -/
theorem compile {w : ℕ} (hT : GenusSuperadditive) (S : PlanarSimulator w) :
    SolvableSubgroups (CompMonoid S) ∧
    ∀ {n : ℕ} (C : LCircuit A5 n w) (D : ℕ), D ≤ C.depth →
      ∃ (s : ℕ) (prog : Fin s → Program A5 n (CompMonoid S))
        (Δ : (Fin s → CompMonoid S) → Row w → Row w),
        s ≤ C.genus + 1 ∧
        (∀ j : Fin n, ∑ σ, (prog σ).reads j = C.litsSeg 0 D j) ∧
        ∀ (x : Fin n → A5) (q : Row w), Δ (fun σ => (prog σ).eval x) q = C.run x 0 D q := by
  refine ⟨SolvableSubgroups.prod S.solvable
    (SolvableSubgroups.of_idem fun u => funext fun i => OW.mul_idem (u i)), ?_⟩
  intro n C D hD
  obtain ⟨wit, progs, Δ, hlen, hwit, hpw, hreads, heval⟩ :=
    greedy S C D D 0 (Nat.zero_le D) (by omega)
  have hcount := wit_count hT C D hD wit hwit hpw
  refine ⟨progs.length, fun σ => progs[σ.1], fun ms q => Δ (List.ofFn ms) q, by omega, ?_, ?_⟩
  · intro j
    exact (Fin.sum_univ_fun_getElem progs (fun π => Program.reads π j)).trans (hreads j)
  · intro x q
    have h := ofFn_getElem_map progs (fun π : Program A5 n (CompMonoid S) => Program.eval π x)
    exact (congrArg (fun l => Δ l q) h).trans (heval x q)

end GenusReadBounds
