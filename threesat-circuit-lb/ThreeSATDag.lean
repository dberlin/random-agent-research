module

public import ThreeSATGates
public import Mathlib.Tactic.Convert
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! A gate is named by a natural number. Its two predecessors have strictly smaller
levels. Values are annotated by their complete truth functions, with a local equation
at every gate; the equations determine all annotations by topological induction. -/
namespace ThreeSAT

abbrev Fn (V : Type) := (V → Bool) → Bool
abbrev Node (V : Type) := Sum V ℕ
variable {V : Type}

def level : Node V → ℕ
  | .inl _ => 0
  | .inr i => i + 1

def Known (A : Finset V) (S : Finset (Node V)) (n : Node V) : Prop :=
  (∃ x ∈ A, n = .inl x) ∨ n ∈ S

def Prior (A : Finset V) (S : Finset (Node V)) (g n : Node V) : Prop :=
  Known A S n ∧ level n < level g

/-- A cost-free output: constant or a (possibly complemented) wire. -/
inductive Free (P : Node V → Prop) (v : Node V → Fn V) : Fn V → Prop where
  | fixed (b : Bool) : Free P v (fun _ => b)
  | wire (n : Node V) (hn : P n) (p : Bool → Bool) : Free P v (fun t => p (v n t))

namespace Free
variable {P Q : Node V → Prop} {v r : Node V → Fn V} {f : Fn V}

theorem self {n : Node V} (hn : P n) : Free P v (v n) := .wire n hn id

theorem rep (h : Free P v f) : (∃ b, f = fun _ => b) ∨ ∃ n, P n ∧ ∃ p : Bool → Bool,
    f = fun t => p (v n t) := by
  cases h with
  | fixed b => exact .inl ⟨b, rfl⟩
  | wire n hn p => exact .inr ⟨n, hn, p, rfl⟩

theorem unary (h : Free P v f) (p : Bool → Bool) : Free P v (fun t => p (f t)) := by
  cases h with
  | fixed b => exact .fixed (p b)
  | wire n hn q => exact .wire n hn (p ∘ q)

theorem bind (h : Free P v f) (k : ∀ n, P n → Free Q r (v n)) : Free Q r f := by
  cases h with
  | fixed b => exact .fixed b
  | wire n hn p => exact (k n hn).unary p

theorem mono (h : Free P v f) (k : ∀ n, P n → Q n) : Free Q v f :=
  h.bind fun n hn => .self (k n hn)

theorem substInput (h : Free P v f) (ρ : (V → Bool) → V → Bool)
    (k : ∀ n, P n → Free Q r (v n ∘ ρ)) : Free Q r (f ∘ ρ) := by
  cases h with
  | fixed b => exact .fixed b
  | wire n hn p => exact (k n hn).unary p

end Free

def join (o : Gate) (x y : Fn V) : Fn V := fun t => o.run (x t) (y t)

/-- A single local computation, allowing arbitrary bypass wires at both ports. -/
def Budget (P : Node V → Prop) (v : Node V → Fn V) (f : Fn V) (w : ℕ) : Prop :=
  Free P v f ∨ ∃ (o : Gate) (x y : Fn V), o.wt ≤ w ∧ Free P v x ∧ Free P v y ∧ f = join o x y

structure Cell (V : Type) where
  l : Node V
  r : Node V
  op : Gate

def Valid (P : Node V → Prop) (v : Node V → Fn V) (f : Fn V) (w : ℕ) (c : Cell V) : Prop :=
  P c.l ∧ P c.r ∧ c.op.wt ≤ w ∧ f = join c.op (v c.l) (v c.r)

variable {P Q : Node V → Prop} {v : Node V → Fn V} {f : Fn V} {w : ℕ}

theorem Budget.mono (h : Budget P v f w) (k : ∀ n, P n → Free Q v (v n)) :
    Budget Q v f w := by
  rcases h with h | ⟨o, x, y, ho, hx, hy, rfl⟩
  · exact .inl (h.bind k)
  · exact .inr ⟨o, x, y, ho, hx.bind k, hy.bind k, rfl⟩

theorem Budget.normalize (h : Budget P v f w) (hf : ¬Free P v f) :
    ∃ c, Valid P v f w c := by
  rcases h with h | ⟨o, x, y, ho, hx, hy, rfl⟩
  · exact (hf h).elim
  cases hx with
  | fixed b => exact (hf (hy.unary (o.run b))).elim
  | wire i hi p =>
    cases hy with
    | fixed b => exact (hf (Free.wire i hi (fun a => o.run (p a) b))).elim
    | wire j hj q =>
      rcases Gate.unary p with hp | hp
      · apply False.elim; apply hf
        convert Free.wire j hj (fun b => o.run (p false) (q b)) using 1
        funext t; exact congrArg (fun b => o.run b (q (v j t))) (hp (v i t))
      rcases Gate.unary q with hq | hq
      · apply False.elim; apply hf
        convert Free.wire i hi (fun b => o.run (p b) (q false)) using 1
        funext t; exact congrArg (o.run (p (v i t))) (hq (v j t))
      refine ⟨⟨i, j, Gate.absorb (p false) (q false) o⟩, hi, hj, ?_, ?_⟩
      · exact (Gate.absorb_wt _ _ _).le.trans ho
      · funext t
        change o.run (p _) (q _) = (Gate.absorb _ _ o).run _ _
        rw [Gate.absorb_run, hp (v i t), hq (v j t)]

/-- The full binary basis. No reduction or minimality is required of the caller;
parallel inputs, dangling gates and arbitrary fan-out are permitted. -/
structure Circuit (A : Finset V) (F : Fn V) where
  gates : Finset (Node V)
  val : Node V → Fn V
  cell : Node V → Cell V
  input : ∀ x ∈ A, ∀ t, val (.inl x) t = t x
  step : ∀ g ∈ gates, Prior A gates g (cell g).l ∧ Prior A gates g (cell g).r ∧
    val g = join (cell g).op (val (cell g).l) (val (cell g).r)
  output : Free (Known A gates) val F

namespace Circuit
variable {A : Finset V} {F : Fn V} (C : Circuit A F)

def weight (g : Node V) := (C.cell g).op.wt
def phi := ∑ g ∈ C.gates, C.weight g
def nonlinear := ∑ g ∈ C.gates, (C.cell g).op.nl
def size := C.gates.card

theorem cost : C.phi + C.nonlinear = 2 * C.size := by
  unfold phi nonlinear weight size
  rw [← Finset.sum_add_distrib]
  simp only [(Gate.cost _).2, Finset.sum_const, mul_comm]
  rfl

theorem positive {g : Node V} (hg : g ∈ C.gates) : 0 < level g :=
  Nat.zero_lt_of_lt (C.step g hg).1.2

theorem input_not_gate (x : V) : (.inl x : Node V) ∉ C.gates :=
  fun h => (Nat.lt_irrefl 0) (C.positive h)

theorem eval {g : Node V} (hg : g ∈ C.gates) (t : V → Bool) :
    C.val g t = (C.cell g).op.run (C.val (C.cell g).l t) (C.val (C.cell g).r t) :=
  congrFun (C.step g hg).2.2 t

end Circuit

/-- Delete every bypassable gate at once, routing any surviving edge through the
chain of deleted wires. This is also the compiler for local rewrites. -/
theorem compact {A : Finset V} {S : Finset (Node V)} {F : Fn V}
    {cost : Node V → ℕ} (hi : ∀ x ∈ A, ∀ t, v (.inl x) t = t x)
    (hs : ∀ g ∈ S, Budget (Prior A S g) v (v g) (cost g))
    (ho : Free (Known A S) v F) : ∃ D : Circuit A F, D.phi ≤ ∑ g ∈ S, cost g := by
  classical
  let T := S.filter fun g => ¬ Free (Prior A S g) v (v g)
  have route : ∀ n, Known A S n → Free (fun i => Known A T i ∧ level i ≤ level n) v (v n) := by
    intro n
    induction n using (measure level).wf.induction with
    | h n ih =>
      intro hn
      rcases hn with hb | hg
      · exact .self ⟨.inl hb, le_rfl⟩
      by_cases h : Free (Prior A S n) v (v n)
      · exact h.bind fun i h' => (ih i h'.2 h'.1).mono fun j hj =>
          ⟨hj.1, hj.2.trans h'.2.le⟩
      · exact .self ⟨.inr (Finset.mem_filter.mpr ⟨hg, h⟩), le_rfl⟩
  have go : ∀ g ∈ T, ∃ c, Valid (Prior A T g) v (v g) (cost g) c := by
    intro g hg
    obtain ⟨hs', hn⟩ := Finset.mem_filter.mp hg
    have b : Budget (Prior A T g) v (v g) (cost g) :=
      (hs g hs').mono fun i h => (route i h.1).mono fun j hj => ⟨hj.1, lt_of_le_of_lt hj.2 h.2⟩
    exact b.normalize fun h => hn (h.mono fun _ h' =>
      ⟨h'.1.imp_right (fun k => (Finset.mem_filter.mp k).1), h'.2⟩)
  let cell : Node V → Cell V := fun g => if h : g ∈ T then (go g h).choose else ⟨g, g, .lin false⟩
  have spec : ∀ g ∈ T, Valid (Prior A T g) v (v g) (cost g) (cell g) := by
    intro g hg
    simpa only [cell, dite_eq_left hg] using (go g hg).choose_spec
  refine ⟨⟨T, v, cell, hi, fun g hg => ⟨(spec g hg).1, (spec g hg).2.1,
    (spec g hg).2.2.2⟩, ho.bind fun n hn => (route n hn).mono fun _ h => h.1⟩, ?_⟩
  change ∑ g ∈ T, (cell g).op.wt ≤ ∑ g ∈ S, cost g
  exact (Finset.sum_le_sum (s := T) (g := cost) fun g hg => (spec g hg).2.2.1).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega))

end ThreeSAT

namespace ThreeSAT
namespace Circuit
variable {V : Type} {A B : Finset V} {F G : Fn V} {C : Circuit A F}
  {x y z g h : Node V} {o : Gate}

/-- A directed edge, including the assertion that the target is a gate. -/
def Edge (D : Circuit A F) (i j : Node V) : Prop :=
  j ∈ D.gates ∧ ((D.cell j).l = i ∨ (D.cell j).r = i)

/-- An oriented view of a gate: first port `x`, second port `y`. -/
def At (D : Circuit A F) (g x y : Node V) (o : Gate) : Prop :=
  g ∈ D.gates ∧ (D.cell g = ⟨x, y, o⟩ ∨ D.cell g = ⟨y, x, o.flip⟩)

theorem at_cell (hg : g ∈ C.gates) : C.At g (C.cell g).l (C.cell g).r (C.cell g).op :=
  ⟨hg, .inl rfl⟩

theorem At.symm (a : C.At g x y o) : C.At g y x o.flip := by
  exact ⟨a.1, by rw [Gate.flip_flip]; exact a.2.symm⟩

theorem At.left (a : C.At g x y o) : C.Edge x g := by
  refine ⟨a.1, ?_⟩; rcases a.2 with e | e <;> simp [e]

theorem At.right (a : C.At g x y o) : C.Edge y g := a.symm.left

theorem At.weight (a : C.At g x y o) : C.weight g = o.wt := by
  rcases a.2 with e | e <;> simp [Circuit.weight, e]

theorem At.eqn (a : C.At g x y o) (t : V → Bool) :
    C.val g t = o.run (C.val x t) (C.val y t) := by
  rw [C.eval a.1]; rcases a.2 with e | e <;> simp [e]

theorem At.ports (a : C.At g x y o) (e : C.Edge z g) : z = x ∨ z = y := by
  rcases a.2 with h | h <;> rcases e.2 with p | p <;> simp [h] at p <;> simp [p]

theorem Edge.view (e : C.Edge x g) : ∃ y o, C.At g x y o := by
  rcases e.2 with rfl | rfl
  · exact ⟨_, _, at_cell e.1⟩
  · exact ⟨_, _, (at_cell e.1).symm⟩

theorem Edge.prior (e : C.Edge x g) : Prior A C.gates g x := by
  rcases e.2 with rfl | rfl
  · exact (C.step g e.1).1
  · exact (C.step g e.1).2.1

theorem Edge.lt (e : C.Edge x g) : level x < level g := e.prior.2

theorem Edge.ne (e : C.Edge x g) : x ≠ g := ne_of_apply_ne level e.lt.ne

theorem Edge.source (e : C.Edge (.inl x') g) : x' ∈ A := by
  rcases e.prior.1 with ⟨a, ha, h⟩ | h
  · cases h; exact ha
  · exact (C.input_not_gate _ h).elim

theorem Edge.pair (e : C.Edge x g) (d : C.Edge y g) (hxy : x ≠ y) : ∃ o, C.At g x y o := by
  obtain ⟨z, o, a⟩ := e.view
  have h := (a.ports d).resolve_left hxy.symm
  exact ⟨o, h.symm ▸ a⟩

/-- A reassigned table of values is a valid rewrite if each gate can be realized
locally, charged no more than before. -/
structure Rewrite (D : Circuit A F) (B : Finset V) (G : Fn V) (v : Node V → Fn V) : Prop where
  input : ∀ x ∈ B, ∀ t, v (.inl x) t = t x
  step : ∀ g ∈ D.gates, Budget (Prior B D.gates g) v (v g) (D.weight g)
  output : Free (Known B D.gates) v G

def Bypass (D : Circuit A F) (B : Finset V) (v : Node V → Fn V) (g : Node V) : Prop :=
  g ∈ D.gates ∧ Free (Prior B D.gates g) v (v g)

variable {v : Node V → Fn V}

theorem Rewrite.cut (r : C.Rewrite B G v) {S : Finset (Node V)}
    (del : ∀ g ∈ S, C.Bypass B v g) :
    ∃ D : Circuit B G, D.phi + (∑ g ∈ S, C.weight g) ≤ C.phi := by
  classical
  let w (g : Node V) := if g ∈ S then 0 else C.weight g
  have loc : ∀ g ∈ C.gates, Budget (Prior B C.gates g) v (v g) (w g) := by
    intro g hg
    by_cases k : g ∈ S
    · exact .inl (del g k).2
    · simpa only [w, ite_eq_right k] using r.step g hg
  obtain ⟨D, hD⟩ := compact r.input loc r.output
  have sub : S ⊆ C.gates := fun _ h => (del _ h).1
  refine ⟨D, le_trans (Nat.add_le_add_right hD _) ?_⟩
  have he : (∑ g ∈ S, C.weight g) =
      ∑ g ∈ C.gates, if g ∈ S then C.weight g else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ S <;> simp [w, hi]

def Minimal (D : Circuit A F) : Prop := ∀ E : Circuit A F, D.phi ≤ E.phi

theorem Minimal.essential (mi : C.Minimal) (r : C.Rewrite A F v) (h : C.Bypass A v g) : False := by
  classical
  obtain ⟨D, hd⟩ := r.cut (S := {g}) (by simpa using h)
  rw [Finset.sum_singleton] at hd
  have hp : 0 < C.weight g := (Gate.cost _).1
  have := mi D
  omega

theorem original (C : Circuit A F) : C.Rewrite A F C.val := by
  refine ⟨C.input, ?_, C.output⟩
  intro g hg
  obtain ⟨hl, hr, he⟩ := C.step g hg
  exact .inr ⟨(C.cell g).op, _, _, le_rfl, .self hl, .self hr, he⟩

theorem Minimal.separate (mi : C.Minimal) (a : C.At g x y o) : x ≠ y := by
  rintro rfl
  apply mi.essential C.original (g := g)
  refine ⟨a.1, ?_⟩
  have e : C.val g = fun t => o.run (C.val x t) (C.val x t) := funext a.eqn
  rw [e]; exact .wire x a.left.prior (fun z => o.run z z)

/-- No gate can be replaced by any function of a single earlier signal. -/
theorem Minimal.not_wire (mi : C.Minimal) (e : C.Edge x g) (p : Bool → Bool)
    (he : ∀ t, C.val g t = p (C.val x t)) : False := by
  apply mi.essential C.original (g := g)
  refine ⟨e.1, ?_⟩
  rw [funext he]; exact .wire x e.prior p

theorem Minimal.no_opposite (mi : C.Minimal) {a b c d e : Bool}
    (u : C.At g x y (.mul a b c)) (v : C.At h x g (.mul (!a) d e)) : False := by
  apply mi.not_wire v.left (fun s => (Gate.mul (!a) d e).run s ((Gate.mul a b c).run s false))
  intro t; rw [v.eqn, u.eqn]; exact Gate.opposite ..

end Circuit
end ThreeSAT

namespace ThreeSAT
variable {V : Type} {A B : Finset V} {F : Fn V}

/-- A restriction leaves the active coordinates in `B` unchanged, and assigns a
fixed constant to every previously active coordinate outside `B`. -/
structure Fix (A B : Finset V) (ρ : (V → Bool) → V → Bool) : Prop where
  sub : B ⊆ A
  keep : ∀ x ∈ B, ∀ t, ρ t x = t x
  fixed : ∀ x ∈ A, x ∉ B → ∃ c, ∀ t, ρ t x = c

/-- All distinct partial assignments on at most four active bits can be separated
using a common assignment to the remaining bits. -/
def Mixed (A : Finset V) (F : Fn V) : Prop :=
  4 ≤ A.card ∧ ∀ S : Finset V, S ⊆ A → S.card ≤ 4 → ∀ a b : V → Bool,
    (∃ x ∈ S, a x ≠ b x) → ∃ t u, (∀ x ∈ S, t x = a x ∧ u x = b x) ∧
      (∀ x ∉ S, t x = u x) ∧ F t ≠ F u

namespace Circuit
variable {C : Circuit A F} {ρ : (V → Bool) → V → Bool}
  {v : Node V → Fn V} {x y g : Node V}

def restricted (D : Circuit A F) (ρ : (V → Bool) → V → Bool) (n : Node V) : Fn V := D.val n ∘ ρ

def Fixed (v : Node V → Fn V) (n : Node V) : Prop := ∃ b, ∀ t, v n t = b

theorem route (C : Circuit A F) (r : Fix A B ρ) (h : Known A C.gates x) :
    Known B C.gates x ∨ Fixed (C.restricted ρ) x := by
  rcases h with ⟨a, ha, rfl⟩ | h
  · by_cases k : a ∈ B
    · exact .inl (.inl ⟨_, k, rfl⟩)
    obtain ⟨b, hb⟩ := r.fixed a ha k
    exact .inr ⟨b, fun t => (C.input a ha _).trans (hb t)⟩
  · exact .inl (.inr h)

theorem Fixed.free {P : Node V → Prop} (h : Fixed v x) : Free P v (v x) := by
  obtain ⟨b, hb⟩ := h
  rw [funext hb]; exact .fixed b

theorem Edge.route (e : C.Edge x g) (r : Fix A B ρ) :
    Free (Prior B C.gates g) (C.restricted ρ) (C.restricted ρ x) := by
  rcases C.route r e.prior.1 with h | h
  · exact .self ⟨h, e.lt⟩
  · exact h.free

theorem restrict (C : Circuit A F) (r : Fix A B ρ) : C.Rewrite B (F ∘ ρ) (C.restricted ρ) := by
  refine ⟨fun x hx t => (C.input x (r.sub hx) _).trans (r.keep x hx t), ?_, ?_⟩
  · intro g hg
    have a := at_cell hg
    exact .inr ⟨_, _, _, le_rfl, a.left.route r, a.right.route r, funext fun t => a.eqn (ρ t)⟩
  · apply C.output.substInput ρ
    intro n hn
    rcases C.route r hn with h | h
    · exact .self h
    · exact h.free

theorem Edge.bypass (e : C.Edge x g) (r : Fix A B ρ) (h : Fixed (C.restricted ρ) x) :
    C.Bypass B (C.restricted ρ) g := by
  obtain ⟨y, o, a⟩ := e.view
  obtain ⟨b, hb⟩ := h
  have eq : C.restricted ρ g = fun t => o.run b (C.restricted ρ y t) := by
    funext t
    exact (a.eqn (ρ t)).trans (congrArg (fun q => o.run q (C.restricted ρ y t)) (hb t))
  refine ⟨e.1, ?_⟩; rw [eq]; exact (a.right.route r).unary (o.run b)

theorem At.both {o : Gate} (a : C.At g x y o) (hx : Fixed (C.restricted ρ) x)
    (hy : Fixed (C.restricted ρ) y) : Fixed (C.restricted ρ) g := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := hy
  refine ⟨o.run b c, fun t => (a.eqn (ρ t)).trans ?_⟩
  exact congrArg₂ o.run (hb t) (hc t)

theorem At.kill {a b c : Bool} (e : C.At g x y (.mul a b c))
    (hx : ∀ t, C.restricted ρ x t = a) : ∀ t, C.restricted ρ g t = c := by
  intro t
  change C.val g (ρ t) = c
  rw [e.eqn, show C.val x (ρ t) = a from hx t, Gate.kill]

theorem At.fire {a b c : Bool} (e : C.At g x y (.mul a b c))
    (hx : ∀ t, C.restricted ρ x t = !a) (hy : ∀ t, C.restricted ρ y t = !b) :
    ∀ t, C.restricted ρ g t = !c := by
  intro t
  change C.val g (ρ t) = !c
  rw [e.eqn, show C.val x (ρ t) = !a from hx t, show C.val y (ρ t) = !b from hy t, Gate.fire]

def Drop (D : Circuit A F) (k : ℕ) : Prop :=
  ∃ B ρ, Fix A B ρ ∧ B.card + k = A.card ∧ ∃ E : Circuit B (F ∘ ρ), E.phi + 4 * k ≤ D.phi

def Stuck (D : Circuit A F) : Prop := ¬(D.Drop 1 ∨ D.Drop 2)

theorem Stuck.bound (s : C.Stuck) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (r : Fix A B ρ) (hc : B.card + k = A.card) (rew : C.Rewrite B (F ∘ ρ) v)
    {S : Finset (Node V)} (del : ∀ g ∈ S, C.Bypass B v g) : (∑ g ∈ S, C.weight g) < 4 * k := by
  by_contra! h
  obtain ⟨D, hd⟩ := rew.cut del
  have d : C.Drop k := ⟨B, ρ, r, hc, D, (Nat.add_le_add_left h _).trans hd⟩
  apply s; rcases hk with rfl | rfl
  · exact .inl d
  · exact .inr d

theorem weight_pos (C : Circuit A F) (g : Node V) : 0 < C.weight g := (Gate.cost _).1

/-- Four distinct bypasses contradict a stuck one-bit restriction. -/
theorem Stuck.four (s : C.Stuck) (r : Fix A B ρ) (hc : B.card + 1 = A.card)
    (rw : C.Rewrite B (F ∘ ρ) v) {a b c d : Node V} (ha : C.Bypass B v a)
    (hb : C.Bypass B v b) (hc' : C.Bypass B v c) (hd : C.Bypass B v d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  classical
  have h := s.bound (.inl rfl) r hc rw (S := {a, b, c, d}) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro g (rfl | rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc'
    · exact hd)
  simp [ab, ac, ad, bc, bd, cd] at h
  have := C.weight_pos a; have := C.weight_pos b; have := C.weight_pos c; have := C.weight_pos d
  omega

end Circuit
end ThreeSAT

namespace ThreeSAT
variable {V : Type} {A B : Finset V} {F : Fn V} {x y : V}

noncomputable def put (x : V) (b : Bool) (t : V → Bool) (i : V) : Bool := by
  classical
  exact if i = x then b else t i

@[simp] theorem put_self (x : V) (b : Bool) (t : V → Bool) : put x b t x = b := by
  simp [put]

theorem put_other (h : y ≠ x) (b : Bool) (t : V → Bool) : put x b t y = t y := by
  simp [put, h]

section
variable [DecidableEq V]

theorem fix_one (_hx : x ∈ A) (b : Bool) : Fix A (A.erase x) (put x b) := by
  refine ⟨Finset.erase_subset _ _, fun i hi => put_other (Finset.mem_erase.mp hi).1 b, ?_⟩
  intro i hi h
  have hix : i = x := by by_contra hn; exact h (Finset.mem_erase.mpr ⟨hn, hi⟩)
  subst i; exact ⟨b, put_self x b⟩

theorem erase_one (hx : x ∈ A) : (A.erase x).card + 1 = A.card :=
  Finset.card_erase_add_one hx

end

theorem Fix.trans {D : Finset V} {ρ σ : (V → Bool) → V → Bool}
    (r : Fix A B ρ) (s : Fix B D σ) : Fix A D (ρ ∘ σ) := by
  refine ⟨s.sub.trans r.sub, fun i hi t => (r.keep i (s.sub hi) _).trans (s.keep i hi t), ?_⟩
  intro i hi h
  by_cases k : i ∈ B
  · obtain ⟨c, hc⟩ := s.fixed _ k h
    exact ⟨c, fun t => (r.keep i k _).trans (hc t)⟩
  · obtain ⟨c, hc⟩ := r.fixed _ hi k
    exact ⟨c, fun t => hc (σ t)⟩

theorem Mixed.vary (m : Mixed A F) {S : Finset V} (hs : S ⊆ A) (hk : S.card ≤ 3)
    (a : V → Bool) : ∃ t u, (∀ i ∈ S, t i = a i ∧ u i = a i) ∧ F t ≠ F u := by
  classical
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_notMem_of_card_lt_card (show S.card < A.card by
    have := m.1; omega)
  have sub : insert i S ⊆ A := Finset.insert_subset hi hs
  have sz : (insert i S).card ≤ 4 := by rw [Finset.card_insert_of_notMem h]; omega
  obtain ⟨t, u, ht, _, hn⟩ := m.2 _ sub sz (put i false a) (put i true a) ⟨i, by simp, by simp⟩
  refine ⟨t, u, ?_, hn⟩
  intro j hj
  have hji : j ≠ i := fun e => h (e ▸ hj)
  simpa only [put_other hji] using ht j (Finset.mem_insert_of_mem hj)

namespace Circuit
variable {C : Circuit A F} {g j : Node V}

def NotOut (D : Circuit A F) (g : Node V) : Prop :=
  ∀ p : Bool → Bool, (∀ t, F t = p (D.val g t)) → False

theorem notOut_of_fixed (C : Circuit A F) (m : Mixed A F) {S : Finset V}
    (hs : S ⊆ A) (hk : S.card ≤ 3) (a : V → Bool) (b : Bool)
    (he : ∀ t, (∀ i ∈ S, t i = a i) → C.val g t = b) : C.NotOut g := by
  intro p hp
  obtain ⟨t, u, h, n⟩ := m.vary hs hk a
  apply n; rw [hp t, hp u, he t (fun i hi => (h i hi).1), he u (fun i hi => (h i hi).2)]

theorem notOut_input (C : Circuit A F) (m : Mixed A F) (hx : x ∈ A) : C.NotOut (.inl x) := by
  apply C.notOut_of_fixed m (Finset.singleton_subset_iff.mpr hx) (by simp) (fun _ => false) false
  exact fun t h => (C.input _ hx t).trans (h x (Finset.mem_singleton_self _))

theorem notOut_one (C : Circuit A F) (m : Mixed A F) (hx : x ∈ A) {a : Bool}
    (h : Fixed (C.restricted (put x a)) g) : C.NotOut g := by
  obtain ⟨b, hb⟩ := h
  apply C.notOut_of_fixed m (Finset.singleton_subset_iff.mpr hx) (by simp) (fun _ => a) b
  intro t he
  have ht : put x a t = t := by
    funext i; by_cases e : i = x
    · subst i; exact (put_self x a t).trans (he x (Finset.mem_singleton_self _)).symm
    · exact put_other e a t
  exact (congrArg (C.val g) ht.symm).trans (hb t)

/-- Separation cannot cross a set of stopped gates. This supports an arbitrary
number of parallel paths and does not require a formula (tree) representation. -/
theorem block (C : Circuit A F) (t u : V → Bool) (bad : Node V → Prop)
    (hin : ∀ i ∈ A, t i ≠ u i → bad (.inl i)) (hout : ∀ i, bad i → C.NotOut i)
    (barrier : ∀ i j, bad i → C.Edge i j → bad j ∨ C.val j t = C.val j u) : F t = F u := by
  have prop : ∀ i, Known A C.gates i → C.val i t ≠ C.val i u → bad i := by
    intro i
    induction i using (measure level).wf.induction with
    | h i ih =>
      rintro (⟨x, hx, rfl⟩ | hg) he
      · rw [C.input x hx, C.input x hx] at he; exact hin x hx he
      have aux : ∀ j, C.Edge j i → C.val j t ≠ C.val j u → bad i := fun j e h =>
        (barrier j i (ih j e.lt e.prior.1 h) e).resolve_right he
      have a := at_cell hg
      by_cases l : C.val (C.cell i).l t = C.val (C.cell i).l u
      · apply aux _ a.right
        intro r; apply he; rw [a.eqn, a.eqn u, l, r]
      · exact aux _ a.left l
  rcases C.output.rep with ⟨_, hF⟩ | ⟨n, hn, p, hF⟩
  · exact (congrFun hF t).trans (congrFun hF u).symm
  · have h : C.val n t = C.val n u := by
      by_contra h; exact hout n (prop n hn h) p (congrFun hF)
    exact (congrFun hF t).trans ((congrArg p h).trans (congrFun hF u).symm)

/-- A gate whose immediate inputs are both variables. -/
def Bottom (D : Circuit A F) (g : Node V) : Prop :=
  ∃ x y o, D.At g (.inl x) (.inl y) o

theorem Bottom.notOut (a : C.Bottom g) (m : Mixed A F) : C.NotOut g := by
  classical
  obtain ⟨x, y, o, h⟩ := a
  have sub : ({x,y} : Finset V) ⊆ A := Finset.insert_subset h.left.source
    (Finset.singleton_subset_iff.mpr h.right.source)
  apply C.notOut_of_fixed m sub ((Finset.card_insert_le _ _).trans (by simp))
    (fun _ => false) (o.run false false)
  intro t ht
  rw [h.eqn, C.input x h.left.source, C.input y h.right.source, ht x (by simp), ht y (by simp)]

theorem Bottom.noGate (a : C.Bottom g) (e : C.Edge j g) (hj : j ∈ C.gates) : False := by
  obtain ⟨x, y, o, h⟩ := a
  rcases h.ports e with rfl | rfl <;> exact C.input_not_gate _ hj

end Circuit
end ThreeSAT

namespace ThreeSAT.Circuit
variable {V : Type} {A : Finset V} {F : Fn V} {C : Circuit A F} {g i j : Node V}

/-- Re-evaluate the DAG after replacing one gate by a constant. -/
noncomputable def perturb (C : Circuit A F) (g : Node V) (b : Bool) (i : Node V) : Fn V := by
  classical
  exact if h : i ∈ C.gates then
    if i = g then fun _ => b else
      join (C.cell i).op (C.perturb g b (C.cell i).l) (C.perturb g b (C.cell i).r)
    else C.val i
termination_by level i
decreasing_by
  · exact (C.step i h).1.2
  · exact (C.step i h).2.1.2

theorem perturb_input (C : Circuit A F) (g : Node V) (b : Bool) (x : V) :
    C.perturb g b (.inl x) = C.val (.inl x) := by
  rw [perturb, dite_eq_right (C.input_not_gate x)]

theorem perturb_gate (C : Circuit A F) (g : Node V) (b : Bool) (hi : i ∈ C.gates) (h : i ≠ g) :
    C.perturb g b i = join (C.cell i).op (C.perturb g b (C.cell i).l)
      (C.perturb g b (C.cell i).r) := by
  rw [perturb, dite_eq_left hi, ite_eq_right h]

theorem At.perturb_eqn {x y : Node V} {o : Gate} (a : C.At i x y o) (h : i ≠ g)
    (b : Bool) (t : V → Bool) : C.perturb g b i t = o.run (C.perturb g b x t) (C.perturb g b y t) := by
  rw [perturb_gate _ _ _ a.1 h]
  rcases a.2 with e | e <;> simp [join, e]

theorem perturb_same (C : Circuit A F) (g : Node V) {b : Bool} {t : V → Bool}
    (hb : C.val g t = b) (i : Node V) : C.perturb g b i t = C.val i t := by
  classical
  induction i using (measure level).wf.induction with
  | h i ih =>
    by_cases hg : i ∈ C.gates
    · by_cases e : i = g
      · subst i; rw [perturb, dite_eq_left hg, ite_eq_left rfl]; exact hb.symm
      · rw [perturb_gate _ _ _ hg e, C.eval hg]
        exact congrArg₂ (C.cell i).op.run (ih _ (C.step i hg).1.2) (ih _ (C.step i hg).2.1.2)
    · rw [perturb, dite_eq_right hg]

/-- The perturbed value must reach an output. We state the cut version: a set of
nonoutput gates containing the changed gate has a changed outgoing edge. -/
theorem Minimal.escape (mi : C.Minimal) (hg : g ∈ C.gates) (b : Bool)
    (S : Node V → Prop) (hs : S g) (ho : ∀ n, S n → C.NotOut n) :
    ∃ i j, S i ∧ C.Edge i j ∧ ¬S j ∧ C.perturb g b j ≠ C.val j := by
  classical
  by_contra! no
  have same : ∀ i, ¬S i → C.perturb g b i = C.val i := by
    intro i
    induction i using (measure level).wf.induction with
    | h i ih =>
      intro hi
      by_cases k : i ∈ C.gates
      · have a := at_cell k
        have ne : i ≠ g := fun e => hi (e.symm ▸ hs)
        by_cases l : S (C.cell i).l
        · exact no _ _ l a.left hi
        by_cases r : S (C.cell i).r
        · exact no _ _ r a.right hi
        rw [perturb_gate _ _ _ k ne, ih _ a.left.lt l, ih _ a.right.lt r]
        exact (C.step i k).2.2.symm
      · rw [perturb, dite_eq_right k]
  have change : C.perturb g b g = fun _ => b := by rw [perturb, dite_eq_left hg, ite_eq_left rfl]
  apply mi.essential (v := C.perturb g b) (g := g)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx t; rw [perturb_input, C.input _ hx]
    · intro i hi
      by_cases e : i = g
      · subst i; rw [change]; exact .inl (.fixed b)
      exact .inr ⟨(C.cell i).op, _, _, le_rfl, .self (C.step i hi).1, .self (C.step i hi).2.1,
        C.perturb_gate g b hi e⟩
    · rcases C.output.rep with ⟨c, he⟩ | ⟨n, hn, p, he⟩
      · exact he.symm ▸ Free.fixed (v := C.perturb g b) (P := Known A C.gates) c
      · have hn' : ¬S n := fun h => ho n h p (congrFun he)
        convert Free.wire n hn p (v := C.perturb g b) using 1
        rw [same n hn']; exact he
  · exact ⟨hg, by rw [change]; exact .fixed b⟩

theorem Minimal.child (mi : C.Minimal) (hg : g ∈ C.gates) (ho : C.NotOut g) : ∃ i, C.Edge g i := by
  obtain ⟨_, j, rfl, e, _⟩ := mi.escape hg false (fun i => i = g) rfl (by rintro _ rfl; exact ho)
  exact ⟨j, e⟩

/-- With one child it suffices to rewrite that child; all other formulas can be
reused verbatim. This common compiler is used for M2, the mux, and dead siblings. -/
def Only (D : Circuit A F) (g j : Node V) := ∀ i, D.Edge g i → i = j

noncomputable def blank (v : Node V → Fn V) (g i : Node V) : Fn V := by
  classical
  exact if i = g then (fun _ => false) else v i

@[simp] theorem blank_self (v : Node V → Fn V) (g : Node V) :
    blank v g g = fun _ => false := by simp [blank]

theorem blank_other {v : Node V → Fn V} (h : i ≠ g) : blank v g i = v i := by simp [blank, h]

theorem blank_out {B : Finset V} {ρ : (V → Bool) → V → Bool}
    (r : Fix A B ρ) (h : C.NotOut g) :
    Free (Known B C.gates) (blank (C.restricted ρ) g) (F ∘ ρ) := by
  rcases C.output.rep with ⟨c, he⟩ | ⟨i, hi, p, he⟩
  · convert Free.fixed (P := Known B C.gates) (v := blank (C.restricted ρ) g) c using 1
    exact funext fun t => congrFun he (ρ t)
  · have ne : i ≠ g := by rintro rfl; exact h p (congrFun he)
    rcases C.route r hi with k | k
    · convert Free.wire i k p (v := blank (C.restricted ρ) g) using 1
      rw [blank_other ne]
      exact funext fun t => congrFun he (ρ t)
    · obtain ⟨b, hb⟩ := k
      convert Free.fixed (v := blank (C.restricted ρ) g) (P := Known B C.gates) (p b) using 1
      exact funext (fun t => (congrFun he (ρ t)).trans (congrArg p (hb t)))

theorem Edge.blank_route {B : Finset V} {ρ : (V → Bool) → V → Bool}
    (e : C.Edge i j) (r : Fix A B ρ) (ne : i ≠ g) :
    Free (Prior B C.gates j) (blank (C.restricted ρ) g) (C.restricted ρ i) := by
  rcases C.route r e.prior.1 with k | k
  · exact (blank_other (v := C.restricted ρ) ne) ▸
      (Free.self (v := blank (C.restricted ρ) g) (P := Prior B C.gates j) (n := i) ⟨k, e.lt⟩)
  · obtain ⟨b, hb⟩ := k; rw [funext hb]; exact .fixed b

theorem Only.rewrite {B : Finset V} {ρ : (V → Bool) → V → Bool}
    (only : C.Only g j) (hg : g ∈ C.gates) (ho : C.NotOut g) (r : Fix A B ρ)
    (aux : Budget (Prior B C.gates j) (blank (C.restricted ρ) g) (C.restricted ρ j) (C.weight j)) :
    C.Rewrite B (F ∘ ρ) (blank (C.restricted ρ) g) := by
  refine ⟨?_, ?_, blank_out r ho⟩
  · intro x hx t
    have ne : (.inl x : Node V) ≠ g := by rintro rfl; exact C.input_not_gate x hg
    rw [blank_other ne]; exact (C.restrict r).input x hx t
  · intro i hi
    by_cases e : i = g
    · subst i; rw [blank_self]; exact .inl (.fixed false)
    rw [blank_other e]
    by_cases k : i = j
    · subst i; exact aux
    have a := at_cell hi
    have avoid : ∀ z, C.Edge z i → z ≠ g := by
      rintro _ h rfl; exact k (only i h)
    exact .inr ⟨(C.cell i).op, _, _, le_rfl, a.left.blank_route r (avoid _ a.left),
      a.right.blank_route r (avoid _ a.right), funext fun t => a.eqn (ρ t)⟩

end ThreeSAT.Circuit

namespace ThreeSAT

/-- An oriented constructive version of M2 for a nonlinear first gate. -/
theorem Gate.shortcut (a b c : Bool) (h : Gate) :
    (∃ o : Gate, o.wt ≤ h.wt ∧ ∀ x u, h.run x ((Gate.mul a b c).run x u) = o.run x u) ∨
    (∃ d e, h = .mul (!a) d e) := by
  cases h with
  | lin e =>
    left; refine ⟨.mul a (!b) ((a ^^ c) ^^ e), by decide +revert, ?_⟩
    revert a b c e; decide
  | mul f d e =>
    by_cases k : f = a
    · subst f
      left; refine ⟨.mul a ((b ^^ c) ^^ d) e, le_rfl, ?_⟩
      revert a b c d e; decide
    · right; exact ⟨d, e, by rw [show f = !a by cases f <;> cases a <;> simp_all]⟩

namespace Circuit
variable {V : Type} {A : Finset V} {F : Fn V} {C : Circuit A F}
  {x : V} {g h i j u : Node V} {a b c : Bool}

theorem At.killed (p : C.At g (.inl x) u (.mul a b c)) :
    ∀ t, C.restricted (put x a) g t = c :=
  p.kill fun t => (C.input x p.left.source _).trans (put_self x a t)

theorem At.notOut (p : C.At g (.inl x) u (.mul a b c)) (m : Mixed A F) : C.NotOut g :=
  C.notOut_one m p.left.source (a := a) ⟨c, p.killed⟩

theorem Edge.ne_gate (_e : C.Edge (.inl x) g) (hi : i ∈ C.gates) : (.inl x : Node V) ≠ i := by
  rintro rfl; exact C.input_not_gate x hi

/-- M2 implies every nonlinear child of x has a child distinct from any
prescribed other child of x. This form avoids any global fan-out case split. -/
theorem Minimal.outside (mi : C.Minimal) (m : Mixed A F)
    (p : C.At g (.inl x) u (.mul a b c)) (q : C.Edge (.inl x) h) :
    ∃ j, C.Edge g j ∧ j ≠ h := by
  by_contra! hn
  obtain ⟨j, ej⟩ := mi.child p.1 (p.notOut m)
  have hj := hn j ej
  subst j
  obtain ⟨o, w⟩ := q.pair ej (q.ne_gate p.1)
  rcases Gate.shortcut a b c o with ⟨r, hr, he⟩ | ⟨d, e, rfl⟩
  · have fx : Fix A A id := ⟨fun _ t => t, fun _ _ _ => rfl, fun _ h n => (n h).elim⟩
    have rew : C.Rewrite A F (blank (C.restricted id) g) := by
      apply Only.rewrite hn p.1 (p.notOut m) fx
      have pv : Prior A C.gates h u := ⟨p.right.prior.1, lt_trans p.right.lt ej.lt⟩
      refine .inr ⟨r, C.val (.inl x), C.val u, w.weight.symm ▸ hr, ?_, ?_, ?_⟩
      · exact q.blank_route fx (q.ne_gate p.1)
      · have e : blank (C.restricted id) g u = C.val u := blank_other p.right.ne
        rw [← e]; exact .self pv
      · funext t; change C.val h t = r.run _ _
        rw [w.eqn, p.eqn]; exact he _ _
    exact mi.essential rew (g := g) ⟨p.1, by rw [blank_self]; exact .fixed false⟩
  · exact mi.no_opposite p w

section
variable [DecidableEq V]

theorem Edge.drop (e : C.Edge (.inl x) g) (b : Bool) :
    C.Bypass (A.erase x) (C.restricted (put x b)) g :=
  e.bypass (fix_one e.source b) ⟨b, fun t => (C.input x e.source _).trans (put_self x b t)⟩

theorem At.drop_child (p : C.At g (.inl x) u (.mul a b c)) (e : C.Edge g j) :
    C.Bypass (A.erase x) (C.restricted (put x a)) j :=
  e.bypass (fix_one p.left.source a) ⟨c, p.killed⟩

theorem Stuck.pair (s : C.Stuck) (p : C.Edge (.inl x) g) (q : C.Edge (.inl x) h) (ne : g ≠ h) :
    C.weight g + C.weight h < 4 := by
  classical
  have r := fix_one p.source false
  have d := s.bound (.inl rfl) r (erase_one p.source) (C.restrict r) (S := {g, h}) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro j (rfl | rfl)
    · exact p.drop _
    · exact q.drop _)
  simpa [ne] using d

theorem Stuck.triple (s : C.Stuck) (p : C.At g (.inl x) u (.mul a b c))
    (q : C.Edge (.inl x) h) (ne : g ≠ h) (e : C.Edge g j) (nj : j ≠ h) :
    C.weight g + (C.weight h + C.weight j) < 4 := by
  classical
  have r := fix_one p.left.source a
  have d := s.bound (.inl rfl) r (erase_one p.left.source) (C.restrict r) (S := {g, h, j}) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro i (rfl | rfl | rfl)
    · exact p.left.drop _
    · exact q.drop _
    · exact p.drop_child e)
  simpa [ne, e.ne, nj.symm] using d

end

/-- Consequences of the nonexistence of an elimination step. -/
structure Hard (D : Circuit A F) : Prop where
  mixed : Mixed A F
  min : D.Minimal
  stuck : D.Stuck

namespace Hard

theorem no_linear (H : C.Hard) (p : C.At g (.inl x) u (.lin c))
    (q : C.Edge (.inl x) h) (ne : g ≠ h) : False := by
  classical
  obtain ⟨v, o, a⟩ := q.view
  cases o with
  | lin d =>
    have t := H.stuck.pair p.left q ne
    rw [p.weight, a.weight] at t; exact Nat.lt_irrefl 4 t
  | mul d e f =>
    obtain ⟨j, ej, nj⟩ := H.min.outside H.mixed a p.left
    have t := H.stuck.triple a p.left ne.symm ej nj
    rw [a.weight, p.weight] at t
    have := C.weight_pos j; simp only [Gate.wt] at t; omega

theorem nonlinear (H : C.Hard) (p : C.Edge (.inl x) g)
    (q : C.Edge (.inl x) h) (ne : g ≠ h) : ∃ u a b c, C.At g (.inl x) u (.mul a b c) := by
  obtain ⟨v, o, w⟩ := p.view
  cases o with
  | lin k => exact (H.no_linear w q ne).elim
  | mul d e f => exact ⟨v, d, e, f, w⟩

theorem same (H : C.Hard) {v : Node V} {d e : Bool}
    (p : C.At g (.inl x) u (.mul a b c)) (q : C.At h (.inl x) v (.mul a d e))
    (ne : g ≠ h) : False := by
  classical
  obtain ⟨j, ej, nj⟩ := H.min.outside H.mixed p q.left
  obtain ⟨i, ei, ni⟩ := H.min.outside H.mixed q p.left
  have r := fix_one p.left.source a
  have four := fun {d : Node V} => H.stuck.four (d := d) r (erase_one p.left.source) (C.restrict r)
    (p.left.drop a) (q.left.drop a) (p.drop_child ej)
  by_cases k : j = i
  · subst i
    obtain ⟨o, w⟩ := ej.pair ei ne
    have z := w.both (ρ := put x a) ⟨c, p.killed⟩ ⟨e, q.killed⟩
    obtain ⟨l, el⟩ := H.min.child w.1 (C.notOut_one H.mixed p.left.source z)
    exact four (el.bypass r z) ne ej.ne (ne_of_apply_ne level (lt_trans ej.lt el.lt).ne)
      ei.ne (ne_of_apply_ne level (lt_trans ei.lt el.lt).ne) el.ne
  · exact four (q.drop_child ei) ne ej.ne ni.symm nj.symm ei.ne k

theorem opposite (H : C.Hard) (p : C.At g (.inl x) u (.mul a b c))
    (q : C.Edge (.inl x) h) (ne : g ≠ h) : ∃ v d e, C.At h (.inl x) v (.mul (!a) d e) := by
  obtain ⟨v, f, d, e, w⟩ := H.nonlinear q p.left ne.symm
  have neq : f ≠ a := by rintro rfl; exact H.same p w ne
  have : f = !a := by cases f <;> cases a <;> simp_all
  exact ⟨v, d, e, this ▸ w⟩

theorem two (H : C.Hard) (p : C.At g (.inl x) u (.mul a b c))
    (q : C.Edge (.inl x) h) (ne : g ≠ h) (e : C.Edge (.inl x) j) : j = g ∨ j = h := by
  by_cases k : j = g
  · exact .inl k
  obtain ⟨_, _, _, v⟩ := H.opposite p q ne
  obtain ⟨_, _, _, w⟩ := H.opposite p e (Ne.symm k)
  exact .inr (by by_contra n; exact H.same w v n)

theorem apart (H : C.Hard) (p : C.At g (.inl x) u (.mul a b c))
    (q : C.Edge (.inl x) h) (ne : g ≠ h) : ¬C.Edge g h := by
  obtain ⟨v, _, _, w⟩ := H.opposite p q ne
  intro e
  have ev := (w.ports e).resolve_left (q.ne_gate p.1).symm
  subst v; exact H.min.no_opposite p w

theorem unique (H : C.Hard) (p : C.At g (.inl x) u (.mul a b c))
    (q : C.Edge (.inl x) h) (ne : g ≠ h) (ej : C.Edge g j) : C.Only g j := by
  classical
  intro i ei
  by_contra k
  have r := fix_one p.left.source a
  exact H.stuck.four r (erase_one p.left.source) (C.restrict r) (p.left.drop a) (q.drop a)
    (p.drop_child ei) (p.drop_child ej) ne ei.ne ej.ne
    (by rintro rfl; exact H.apart p q ne ei) (by rintro rfl; exact H.apart p q ne ej) k

end Hard
end Circuit
end ThreeSAT

namespace ThreeSAT.Circuit
variable {V : Type} {A : Finset V} {F : Fn V} {C : Circuit A F}
  {x y : V} {g h j u : Node V} {a b c : Bool}

/-- If a controlling assignment to x stops the only path from y, two distinct
restrictions on the pair are indistinguishable. -/
theorem Hard.another (H : C.Hard) (p : C.At g (.inl x) (.inl y) (.mul a b c)) :
    ∃ i, C.Edge (.inl y) i ∧ i ≠ g := by
  classical
  by_contra! only
  have xy : x ≠ y := fun e => H.min.separate p (congrArg Sum.inl e)
  have sub : ({y,x} : Finset V) ⊆ A := Finset.insert_subset p.right.source
    (Finset.singleton_subset_iff.mpr p.left.source)
  obtain ⟨t, v, hv, he, hd⟩ := H.mixed.2 _ sub ((Finset.card_insert_le _ _).trans (by simp))
    (put y false (fun _ => a)) (put y true (fun _ => a)) ⟨y, by simp, by simp⟩
  have k := hv x (by simp)
  simp only [put_other xy] at k
  apply hd
  apply C.block t v (fun i => i = .inl y)
  · intro i _ n
    by_cases h : i = y
    · rw [h]
    by_cases h' : i = x
    · subst i; exact (n (k.1.trans k.2.symm)).elim
    exact (n (he i (by simp [h, h']))).elim
  · rintro _ rfl; exact C.notOut_input H.mixed p.right.source
  · rintro _ j rfl e; right
    rw [only j e, p.eqn, p.eqn v, C.input _ p.left.source, C.input _ p.left.source, k.1, k.2]
    simp

theorem Hard.bottom_linear (H : C.Hard) (p : C.At g (.inl x) (.inl y) (.lin c)) : False := by
  classical
  have sub : ({x,y} : Finset V) ⊆ A := Finset.insert_subset p.left.source
    (Finset.singleton_subset_iff.mpr p.right.source)
  obtain ⟨t, v, hv, he, hd⟩ := H.mixed.2 _ sub ((Finset.card_insert_le _ _).trans (by simp))
    (fun _ => false) (fun _ => true) ⟨x, by simp, by decide⟩
  have k := hv x (by simp)
  have l := hv y (by simp)
  have eq : C.val g t = C.val g v := by
    rw [p.eqn, p.eqn v, C.input x p.left.source, C.input x p.left.source,
      C.input y p.right.source, C.input y p.right.source, k.1, k.2, l.1, l.2]; rfl
  apply hd
  apply C.block t v (fun i => i = .inl x ∨ i = .inl y)
  · intro i _ n
    have hi : i ∈ ({x,y} : Finset V) := by by_contra z; exact n (he _ z)
    simpa using hi
  · rintro _ (rfl | rfl)
    · exact C.notOut_input H.mixed p.left.source
    · exact C.notOut_input H.mixed p.right.source
  · rintro _ j (rfl | rfl) e
    · right; by_cases k : g = j
      · exact k ▸ eq
      · exact (H.no_linear p e k).elim
    · right; by_cases k : g = j
      · exact k ▸ eq
      · exact (H.no_linear p.symm e k).elim

theorem Hard.bottom (H : C.Hard) (p : C.Bottom g) :
    ∃ x y a b c, C.At g (.inl x) (.inl y) (.mul a b c) := by
  obtain ⟨x,y,o,w⟩ := p
  cases o with
  | lin d => exact (H.bottom_linear w).elim
  | mul d e f => exact ⟨x,y,d,e,f,w⟩

/-- The structure of one endpoint of a bottom gate. -/
structure Arm (D : Circuit A F) (g : Node V) (x : V) (a : Bool) (h : Node V) : Prop where
  other : ∃ u b c, D.At h (.inl x) u (.mul (!a) b c)
  ne : g ≠ h
  two : ∀ j, D.Edge (.inl x) j → j = g ∨ j = h
  apart : ¬D.Edge g h
  single : ∀ j, D.Edge g j → D.Only g j
  alternate : ∀ j, D.Edge h j → D.Only h j

theorem Arm.edge (arm : C.Arm g x a h) : C.Edge (.inl x) h := by
  obtain ⟨_, _, _, p⟩ := arm.other; exact p.left

theorem Arm.notOut (arm : C.Arm g x a h) (m : Mixed A F) : C.NotOut h := by
  obtain ⟨_, _, _, p⟩ := arm.other; exact p.notOut m

theorem Hard.arm (H : C.Hard) (p : C.At g (.inl x) (.inl y) (.mul a b c)) :
    ∃ h, C.Arm g x a h := by
  obtain ⟨h, e, n⟩ := H.another (a := b) (b := a) (c := c) p.symm
  obtain ⟨v, d, f, w⟩ := H.opposite p e n.symm
  exact ⟨h, ⟨v, d, f, w⟩, n.symm, fun _ => H.two p e n.symm, H.apart p e n.symm,
    fun _ => H.unique p e n.symm, fun _ => H.unique w p.left n⟩

/-- The two unused arms cannot be the same gate: off-diagonal assignments
would give identical outputs at both gates. -/
theorem Hard.distinct_arms (H : C.Hard) (p : C.At g (.inl x) (.inl y) (.mul a b c))
    (l : C.Arm g x a h) (r : C.Arm g y b j) : h ≠ j := by
  classical
  rintro rfl
  have xy : x ≠ y := fun e => H.min.separate p (congrArg Sum.inl e)
  have sub : ({x,y} : Finset V) ⊆ A := Finset.insert_subset p.left.source
    (Finset.singleton_subset_iff.mpr p.right.source)
  obtain ⟨t, v, hv, he, hd⟩ := H.mixed.2 _ sub ((Finset.card_insert_le _ _).trans (by simp))
    (put x a (fun _ => !b)) (put x (!a) (fun _ => b)) ⟨x, by simp, by simp⟩
  have k := hv x (by simp); have s := hv y (by simp)
  simp only [put_self] at k
  simp only [put_other xy.symm] at s
  have eq : C.val g t = C.val g v := by
    rw [p.eqn, p.eqn v, C.input x p.left.source t, C.input y p.right.source v, k.1, s.2]
    simp
  have eq' : C.val h t = C.val h v := by
    obtain ⟨_, _, d, pl⟩ := l.other
    obtain ⟨_, _, e, pr⟩ := r.other
    have de : d = e := by
      rcases pl.2 with h₁ | h₁ <;> rcases pr.2 with h₂ | h₂ <;>
        simpa [Gate.flip] using congrArg (fun w => match w.op with
          | Gate.mul _ _ z => z | _ => false) (h₁.symm.trans h₂)
    rw [pr.eqn, pl.eqn v, C.input y p.right.source, C.input x p.left.source, s.1, k.2]
    simp [de]
  apply hd
  apply C.block t v (fun i => i = .inl x ∨ i = .inl y)
  · intro i _ n
    have hi : i ∈ ({x,y} : Finset V) := by by_contra z; exact n (he _ z)
    simpa using hi
  · rintro _ (rfl | rfl)
    · exact C.notOut_input H.mixed p.left.source
    · exact C.notOut_input H.mixed p.right.source
  · rintro _ i (rfl | rfl) e
    · right; rcases l.two _ e with rfl | rfl <;> assumption
    · right; rcases r.two _ e with rfl | rfl <;> assumption

/-- The child of either arm is nonlinear, and receives the killed value on
its noncontrolling row. -/
theorem Hard.child_form (H : C.Hard) (p : C.At g (.inl x) u (.mul a b c))
    (q : C.Edge (.inl x) h) (ne : g ≠ h) (ej : C.Edge g j) :
    ∃ v d e, C.At j g v (.mul (!c) d e) := by
  classical
  have nj : j ≠ h := by rintro rfl; exact H.apart p q ne ej
  obtain ⟨v, o, w⟩ := ej.view
  cases o with
  | lin d =>
    have t := H.stuck.triple p q ne ej nj
    rw [p.weight, w.weight] at t
    have := C.weight_pos h; simp only [Gate.wt] at t; omega
  | mul f d e =>
    by_cases k : f = c
    · subst f
      have r := fix_one p.left.source a
      have z : Fixed (C.restricted (put x a)) j := ⟨e, w.kill p.killed⟩
      obtain ⟨l, el⟩ := H.min.child w.1 (C.notOut_one H.mixed p.left.source z)
      have four := fun {d : Node V} => H.stuck.four (d := d) r (erase_one p.left.source) (C.restrict r)
        (p.left.drop a) (q.drop a) (p.drop_child ej)
      by_cases n : l = h
      · subst l
        obtain ⟨o, u'⟩ := q.pair el (q.ne_gate w.1)
        have zz := u'.both (ρ := put x a)
          ⟨a, fun t => (C.input x q.source _).trans (put_self x a t)⟩ z
        obtain ⟨i, ei⟩ := H.min.child q.1 (C.notOut_one H.mixed q.source zz)
        exact (four (ei.bypass r zz) ne ej.ne
          (ne_of_apply_ne level (lt_trans ej.lt (lt_trans el.lt ei.lt)).ne) nj.symm ei.ne
          (ne_of_apply_ne level (lt_trans el.lt ei.lt).ne)).elim
      · exact (four (el.bypass r z) ne ej.ne (ne_of_apply_ne level (lt_trans ej.lt el.lt).ne)
          nj.symm (Ne.symm n) el.ne).elim
    · have e' : f = !c := by cases f <;> cases c <;> simp_all
      exact ⟨v, d, e, e' ▸ w⟩

end ThreeSAT.Circuit
