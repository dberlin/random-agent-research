import SenderHeadline

/-! Concrete occurrence gates for Theorem 22. The very same wire IDs are used
for the Boolean DAG and its commutative-monoid realization. -/
namespace DepthThree.Sender.Chronology.Funding.Normalization.Basis
open Finset Classical Multiplicative
noncomputable section

variable {n W m q d : ℕ} {X B : Type}

def weighted (a : ℤ) (w : Fin W → ℤ) (E : Finset (Fin W)) (y : Fin W → Bool) : ℤ :=
  a + ∑ e ∈ E, if y e then w e else 0

/-- `q = m` is allowed, as is every divisor. The accepting predicate encodes
an arbitrary subset; each weight is attached to an occurrence, not a source. -/
inductive Gate (W m : ℕ) where
  | conj
  | disj
  | residues (q : ℕ) (dvd : q ∣ m) (a : ℤ) (w : Fin W → ℤ) (accept : ZMod q → Bool)

namespace Gate

def eval (g : Gate W m) (E : Finset (Fin W)) (y : Fin W → Bool) : Bool :=
  match g with
  | .conj => decide (∀ e ∈ E, y e = true)
  | .disj => decide (∃ e ∈ E, y e = true)
  | .residues _ _ a w accept => accept (weighted a w E y)

def State : Gate W m → Type
  | .conj | .disj => Bool
  | .residues .. => Multiplicative (ZMod m)

instance (g : Gate W m) : CommMonoid g.State :=
  match g with
  | .conj | .disj => inferInstanceAs (CommMonoid Bool)
  | .residues .. => inferInstanceAs (CommMonoid (Multiplicative (ZMod m)))

instance [NeZero m] (g : Gate W m) : Fintype g.State :=
  match g with
  | .conj | .disj => inferInstanceAs (Fintype Bool)
  | .residues .. => inferInstanceAs (Fintype (Multiplicative (ZMod m)))

lemma small [NeZero m] (hm : 2 ≤ m) (g : Gate W m) : Fintype.card g.State ≤ m := by
  cases g with
  | conj | disj => change Fintype.card Bool ≤ m; simpa using hm
  | residues =>
    change Fintype.card (Multiplicative (ZMod m)) ≤ m
    rw [Fintype.card_multiplicative, ZMod.card]

def bias : (g : Gate W m) → g.State
  | .conj | .disj => true
  | .residues _ _ a _ _ => ofAdd (a : ZMod m)

def pin : (g : Gate W m) → Fin W → Bool → g.State
  | .conj, _, y => y
  | .disj, _, y => !y
  | .residues _ _ _ w _, e, y => ofAdd ((if y then w e else 0 : ℤ) : ZMod m)

def test : (g : Gate W m) → g.State → Bool
  | .conj, z => z
  | .disj, z => !z
  | .residues q h _ _ accept, z => accept (ZMod.castHom h (ZMod q) (toAdd z))

private lemma all_prod (E : Finset (Fin W)) (y : Fin W → Bool) :
    (∏ e ∈ E, y e) = true ↔ ∀ e ∈ E, y e = true := by
  induction E using Finset.induction_on with
  | empty => simp [Bool.one_eq_true]
  | @insert e E he ih => rw [prod_insert he, Bool.mul_eq_and, Bool.and_eq_true, ih]; simp

lemma realize (g : Gate W m) (E : Finset (Fin W)) (y : Fin W → Bool) :
    g.test (g.bias * ∏ e ∈ E, g.pin e (y e)) = g.eval E y := by
  cases g with
  | conj =>
    change (1 : Bool) * (∏ e ∈ E, y e) = decide (∀ e ∈ E, y e = true)
    rw [one_mul, Bool.eq_iff_iff, decide_eq_true_iff, all_prod]
  | disj =>
    change (!((1 : Bool) * ∏ e ∈ E, !y e)) = decide (∃ e ∈ E, y e = true)
    rw [one_mul, Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true,
      all_prod]
    simp
  | residues q h a w accept =>
    change accept (ZMod.castHom h (ZMod q) (toAdd (ofAdd (a : ZMod m) *
      ∏ e ∈ E, ofAdd ((if y e then w e else 0 : ℤ) : ZMod m)))) = accept (weighted a w E y)
    rw [← ofAdd_sum, ← Int.cast_sum, ← ofAdd_add, ← Int.cast_add]
    exact congrArg accept (map_intCast (ZMod.castHom h (ZMod q)) (weighted a w E y))

end Gate

/-- Ordinary output, before optional complementation. -/
inductive Ordinary (W m : ℕ) where
  | conj
  | disj
  | equal (q : ℕ) (dvd : q ∣ m) (a : ℤ) (w : Fin W → ℤ) (r : ZMod q)

namespace Ordinary

def eval (t : Ordinary W m) (E : Finset (Fin W)) (y : Fin W → Bool) : Bool :=
  match t with
  | .conj => decide (∀ e ∈ E, y e = true)
  | .disj => decide (∃ e ∈ E, y e = true)
  | .equal _ _ a w r => decide ((weighted a w E y : ZMod _) = r)

/-- A zero test modulo `q` becomes one modulo `m`, without fan-in expansion. -/
lemma scale_zero (hm : 2 ≤ m) (h : q ∣ m) (z : ℤ) :
    (↑(m / q) : ZMod m) * z = 0 ↔ (z : ZMod q) = 0 := by
  have pos : 0 < m := by omega
  have k := Nat.div_pos (Nat.le_of_dvd pos h) (Nat.pos_of_dvd_of_pos h pos)
  have eq : (↑m : ℤ) = ↑(m / q) * (↑q : ℤ) := by exact_mod_cast (Nat.div_mul_cancel h).symm
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, eq, Int.mul_dvd_mul_iff_left (by positivity)]

def top (t : Ordinary W m) (neg : Bool) (flip : Fin W → Bool) : Top W m false :=
  match t with
  | .conj => .ordinary true (!neg) 0 fun e x => if flip e ^^ x then 0 else 1
  | .disj => .ordinary true neg 0 fun e x => if flip e ^^ x then 1 else 0
  | .equal q _ a w r => .ordinary false (!neg) (↑(m / q) * ((a - r.val : ℤ) : ZMod m))
      fun e x => ↑(m / q) * ((if flip e ^^ x then w e else 0 : ℤ) : ZMod m)

private lemma invert (neg : Bool) (p : Prop) [Decidable p] :
    ((!neg) ^^ decide (¬p)) = (neg ^^ decide p) := by
  cases neg <;> by_cases h : p <;> simp [h]

lemma realize (hm : 2 ≤ m) (t : Ordinary W m) (neg : Bool) (flip : Fin W → Bool)
    (E : Finset (Fin W)) (x : Fin W → Bool) :
    (t.top neg flip).eval E x = (neg ^^ t.eval E fun e => flip e ^^ x e) := by
  have : Fact (1 < m) := ⟨hm⟩
  cases t with
  | conj =>
    rw [eval, ← invert neg (∀ e ∈ E, (flip e ^^ x e) = true)]
    simp [top, Top.eval, not_forall]
  | disj => simp [top, Top.eval, eval]
  | equal q h a w r =>
    have : NeZero q := ⟨(Nat.pos_of_dvd_of_pos h (by omega)).ne'⟩
    dsimp only [eval, top, Top.eval]
    rw [← invert neg, ← mul_sum, ← mul_add, ← Int.cast_sum, ← Int.cast_add]
    have eq : (a - r.val + ∑ e ∈ E, if flip e ^^ x e then w e else 0) =
        weighted a w E (fun e => flip e ^^ x e) - r.val := by unfold weighted; abel
    rw [eq]
    simp only [Bool.false_eq_true, ite_false, ne_eq, scale_zero hm h]
    simp [sub_eq_zero]

end Ordinary

/-- Acyclic occurrence graph with concrete labels, no evaluation fields. -/
structure Network (X : Type) (n W m : ℕ) (B : Type) where
  src : Fin W → Option B
  dst : Fin W → Option B
  pos : Fin W → Fin n
  pred : Fin W → X → Bool
  flip : Fin W → Bool
  label : B → Gate W m
  dag : WellFounded (fun u v => ∃ e, dst e = some v ∧ src e = some u)

namespace Network
variable (N : Network X n W m B)

def circuit : Circuit X n W B (fun b => (N.label b).State) where
  src := N.src
  dst := N.dst
  pos := N.pos
  pred := N.pred
  bias b := (N.label b).bias
  pin b e y := (N.label b).pin e (N.flip e ^^ y)
  test b := (N.label b).test
  dag := N.dag

def ins (v : Option B) := univ.filter fun e => N.dst e = v

def inputs (x : Fin n → X) (g : B → Bool) (e : Fin W) : Bool :=
  N.flip e ^^ (N.src e).elim (N.pred e (x (N.pos e))) g

lemma gate_eq (x : Fin n → X) (b : B) :
    N.circuit.gate x b = (N.label b).eval (N.ins (some b)) (N.inputs x (N.circuit.gate x)) := by
  rw [Circuit.gate_eq]
  exact (N.label b).realize _ (N.inputs x (N.circuit.gate x))

/-- The Boolean equations determine the entire assignment, even on gates
outside the output cone. Existence uses the actual recursive evaluator. -/
theorem gate_unique (x : Fin n → X) :
    ∃! g : B → Bool, ∀ b, g b = (N.label b).eval (N.ins (some b)) (N.inputs x g) := by
  refine ⟨N.circuit.gate x, N.gate_eq x, ?_⟩
  intro g hg
  funext b
  induction b using N.dag.induction with
  | h b ih =>
    rw [hg, N.gate_eq, ← Gate.realize, ← Gate.realize]
    refine congrArg (N.label b).test (congrArg ((N.label b).bias * ·) (prod_congr rfl ?_))
    intro e he
    refine congrArg ((N.label b).pin e) ?_
    unfold inputs
    cases hs : N.src e with
    | none => rfl
    | some u => exact congrArg (N.flip e ^^ ·) (ih u ⟨e, (mem_filter.mp he).2, hs⟩)

lemma ordinary_eq (hm : 2 ≤ m) (t : Ordinary W m) (neg : Bool) (x : Fin n → X) :
    N.circuit.eval (t.top neg N.flip) x =
      (neg ^^ t.eval (N.ins none) (N.inputs x (N.circuit.gate x))) :=
  t.realize hm neg N.flip _ (N.circuit.bit x (N.circuit.gate x))

lemma symmetric_eq (accept : ℕ → Bool) (x : Fin n → X) :
    N.circuit.eval (.symmetric (fun e y => N.flip e ^^ y) accept : Top W m true) x =
      accept (∑ e ∈ N.ins none, (N.inputs x (N.circuit.gate x) e).toNat) := rfl

lemma wires [Fintype B] : ∑ v : Option B, #(N.circuit.ins v) = W := by
  simpa [Circuit.ins] using sum_fiberwise (univ : Finset (Fin W)) N.circuit.dst (fun _ => 1 : Fin W → ℕ)

end Network
end
end DepthThree.Sender.Chronology.Funding.Normalization.Basis

namespace DepthThree.Sender.Chronology.Funding.Normalization.Circuit
open Finset Classical DepthThree.Sender.Chronology.Funding.Normalization.Basis
noncomputable section

variable {n W m d : ℕ} {X B : Type} {S : B → Type}
variable (C : Circuit X n W B S) (w : Fin W → ℤ)

/-- Only output occurrences are replicated. A zero weight can be dropped. -/
def copies (e : Fin W) : ℕ := if C.dst e = none then (w e).natAbs else 1

abbrev Reps := Σ e : Fin W, Fin (C.copies w e)

def repCost := Fintype.card (C.Reps w)

lemma repCost_eq : C.repCost w = W - #(C.ins none) + ∑ e ∈ C.ins none, (w e).natAbs := by
  have cnt := card_filter_add_card_filter_not (s := univ) (fun e => C.dst e = none)
  rw [card_univ, Fintype.card_fin] at cnt
  simp only [repCost, Reps, Fintype.card_sigma, Fintype.card_fin]
  simp only [copies, sum_ite, sum_const, smul_eq_mul, mul_one, ins]
  omega

lemma repCost_le (K : ℕ) (bound : ∀ e ∈ C.ins none, (w e).natAbs ≤ K) :
    C.repCost w ≤ max 1 K * W := by
  simp only [repCost, Reps, Fintype.card_sigma, Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin W, max 1 K := by
      apply sum_le_sum
      intro e _
      unfold copies
      split
      next he => exact (bound e (mem_filter.mpr ⟨mem_univ _, he⟩)).trans (le_max_right _ _)
      next => exact le_max_left _ _
    _ = _ := by simp [mul_comm]

def origin (i : Fin (C.repCost w)) : Fin W := ((Fintype.equivFin (C.Reps w)).symm i).1

def repeatOut : Circuit X n (C.repCost w) B S where
  src i := C.src (C.origin w i)
  dst i := C.dst (C.origin w i)
  pos i := C.pos (C.origin w i)
  pred i := C.pred (C.origin w i)
  bias := C.bias
  pin b i := C.pin b (C.origin w i)
  test := C.test
  dag := C.dag.mono fun _ _ ⟨i,hd,hs⟩ => ⟨C.origin w i,hd,hs⟩

lemma repeatOut_depth (depth : C.DepthLE d) : (C.repeatOut w).DepthLE d := by
  suffices h : ∀ k v, (C.repeatOut w).chain k v → C.chain k v from
    ⟨depth.1, fun path => depth.2 (h d none path)⟩
  intro k
  induction k with
  | zero => exact fun _ _ => trivial
  | succ k ih =>
    rintro v ⟨i,hi,b,hb,path⟩
    exact ⟨C.origin w i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, b, hb, ih _ path⟩

lemma repeatOut_prod (b : B) {M : Type} [CommMonoid M] (f : Fin W → M) :
    ∏ i ∈ (C.repeatOut w).ins (some b), f (C.origin w i) = ∏ e ∈ C.ins (some b), f e := by
  rw [ins, prod_filter, ins, prod_filter]
  refine (Fintype.prod_equiv (Fintype.equivFin (C.Reps w)).symm _
    (fun p => if C.dst p.1 = some b then f p.1 else 1) (fun _ => rfl)).trans ?_
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun e _ => ?_
  simp only [prod_const, card_univ, Fintype.card_fin]
  by_cases he : C.dst e = some b <;> simp [copies, he]

lemma repeatOut_sum (f : Fin W → ℕ) :
    ∑ i ∈ (C.repeatOut w).ins none, f (C.origin w i) =
      ∑ e ∈ C.ins none, (w e).natAbs * f e := by
  rw [ins, sum_filter, ins, sum_filter]
  refine (Fintype.sum_equiv (Fintype.equivFin (C.Reps w)).symm _
    (fun p => if C.dst p.1 = none then f p.1 else 0) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin]
  by_cases he : C.dst e = none <;> simp [copies, he]

variable [∀ b, CommMonoid (S b)]

lemma repeatOut_gate (x : Fin n → X) : (C.repeatOut w).gate x = C.gate x := by
  funext b
  induction b using C.dag.induction with
  | h b ih =>
    rw [gate_eq, gate_eq C, ← C.repeatOut_prod w b (fun e => C.pin b e (C.bit x (C.gate x) e))]
    refine congrArg (C.test b) (congrArg (C.bias b * ·) (prod_congr rfl ?_))
    intro i hi
    refine congrArg (C.pin b (C.origin w i)) ?_
    change (C.src (C.origin w i)).elim _ ((C.repeatOut w).gate x) =
      (C.src (C.origin w i)).elim _ (C.gate x)
    cases hs : C.src (C.origin w i) with
    | none => rfl
    | some u => exact ih u ⟨C.origin w i, (mem_filter.mp hi).2, hs⟩

/-- A negative weight `-k` contributes `k` votes for the complemented pin
and `-k` to the fixed offset. The output test need not itself be modular. -/
def signedTop (m : ℕ) (flip : Fin W → Bool) (a : ℤ) (accept : ℤ → Bool) :
    Top (C.repCost w) m true :=
  .symmetric (fun i y => let e := C.origin w i; decide (w e < 0) ^^ (flip e ^^ y))
    fun k => accept (a + (∑ e ∈ C.ins none, if w e < 0 then w e else 0) + k)

lemma repeatOut_eval (m : ℕ) (flip : Fin W → Bool) (a : ℤ) (accept : ℤ → Bool)
    (x : Fin n → X) :
    (C.repeatOut w).eval (C.signedTop w m flip a accept) x =
      accept (weighted a w (C.ins none) (fun e => flip e ^^ C.bit x (C.gate x) e)) := by
  rw [eval, C.repeatOut_gate]
  let y := fun e => flip e ^^ C.bit x (C.gate x) e
  let f := fun e => (decide (w e < 0) ^^ y e).toNat
  change accept (a + (∑ e ∈ C.ins none, if w e < 0 then w e else 0) +
    ↑(∑ i ∈ (C.repeatOut w).ins none, f (C.origin w i))) = accept (weighted a w (C.ins none) y)
  rw [C.repeatOut_sum, Nat.cast_sum, add_assoc, ← sum_add_distrib]
  refine congrArg accept (congrArg (a + ·) (sum_congr rfl ?_))
  intro e _
  dsimp only [f]
  by_cases hw : w e < 0
  · cases y e <;> simp [hw, abs_of_neg hw]
  · cases y e <;> simp [hw, Int.natAbs_of_nonneg (not_lt.mp hw)]

end
end DepthThree.Sender.Chronology.Funding.Normalization.Circuit

namespace DepthThree.Sender.Chronology.Funding.Normalization.Basis
open Placement Hierarchy
noncomputable section

variable {n W m d : ℕ} {X B : Type} {sym : Bool}

inductive Readout (W m : ℕ) : Bool → Type
  | ordinary (t : Ordinary W m) (neg : Bool) : Readout W m false
  | symmetric (accept : ℕ → Bool) : Readout W m true
  | residues (q : ℕ) (dvd : q ∣ m) (a : ℤ) (w : Fin W → ℤ)
      (accept : ZMod q → Bool) : Readout W m true

namespace Network
variable (N : Network X n W m B)

/-- Concrete readout on the Boolean values determined by `gate_eq`. -/
def eval (t : Readout W m sym) (x : Fin n → X) : Bool :=
  let y := N.inputs x (N.circuit.gate x)
  match t with
  | .ordinary u neg => neg ^^ u.eval (N.ins none) y
  | .symmetric accept => accept (∑ e ∈ N.ins none, (y e).toNat)
  | .residues _ _ a w accept => accept (weighted a w (N.ins none) y)

/-- Exact compiled wire count. Only the weighted symmetric case changes it,
as quantified by `Circuit.repCost_eq` and `Circuit.repCost_le`. -/
def cost (t : Readout W m sym) : ℕ :=
  match t with
  | .ordinary .. | .symmetric .. => W
  | .residues _ _ _ w _ => N.circuit.repCost w

lemma cost_residues_le (q : ℕ) (h : q ∣ m) (a : ℤ) (w : Fin W → ℤ) (accept : ZMod q → Bool)
    (K : ℕ) (bound : ∀ e ∈ N.ins none, (w e).natAbs ≤ K) :
    N.cost (.residues q h a w accept) ≤ max 1 K * W :=
  N.circuit.repCost_le w K bound

theorem inclusion (hm : 2 ≤ m) (t : Readout W m sym) (depth : N.circuit.DepthLE d) :
    ∃ C : Circuit X n (N.cost t) B (fun b => (N.label b).State),
      ∃ u : Top (N.cost t) m sym, C.DepthLE d ∧ ∀ x, C.eval u x = N.eval t x := by
  cases t with
  | ordinary u neg => exact ⟨N.circuit, u.top neg N.flip, depth, N.ordinary_eq hm u neg⟩
  | symmetric accept =>
    exact ⟨N.circuit, .symmetric (fun e y => N.flip e ^^ y) accept, depth, N.symmetric_eq accept⟩
  | residues q _ a w accept =>
    exact ⟨N.circuit.repeatOut w, N.circuit.signedTop w m N.flip a (fun z => accept z),
      N.circuit.repeatOut_depth w depth, N.circuit.repeatOut_eval w m N.flip a (fun z => accept z)⟩

/-- The original depth bound and all three concrete readouts, with no
additional correctness hypotheses on the gates or on their realization. -/
theorem fixed_depth (d : ℕ) (sym : Bool) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {W : ℕ} {B : Type} [Fintype B] (t : Readout W m sym),
      (∀ N : Network G n W m B, N.circuit.DepthLE d → ∀ f : G → Bool,
        (∃ x y, f x ≠ f y) → (∀ z, N.eval t z = f (List.ofFn z).prod) →
        n * rate (height d sym) n < factor d sym * N.cost t) ∧
      (∀ N : Network Perm n W m B, N.circuit.DepthLE d → ∀ f : Perm → Bool,
        (∃ r : Perm, ∃ x y : G, f (r * x) ≠ f (r * y)) →
        (∀ z, N.eval t z = f (List.ofFn z).prod) →
        n * rate (height d sym) n < factor d sym * N.cost t) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨n₀, large⟩ := Normalization.fixed_depth d sym hm
  refine ⟨n₀, ?_⟩
  intro n hn W B _ t
  constructor
  · intro N depth f varies correct
    obtain ⟨C,u,dep,eq⟩ := N.inclusion hm t depth
    exact (large n hn (S := fun b => (N.label b).State)
      (fun b => Gate.small hm (N.label b)) u).1 C dep f varies fun z => (eq z).trans (correct z)
  · intro N depth f varies correct
    obtain ⟨C,u,dep,eq⟩ := N.inclusion hm t depth
    exact (large n hn (S := fun b => (N.label b).State)
      (fun b => Gate.small hm (N.label b)) u).2 C dep f varies fun z => (eq z).trans (correct z)

end Network
end
end DepthThree.Sender.Chronology.Funding.Normalization.Basis
