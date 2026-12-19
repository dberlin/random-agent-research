module

public import Model

@[expose] public section
namespace Multi.Exec
open Finset
open scoped Classical
universe v w

/-- A stack of indexed read-only ports. A loop index is a constant port. -/
abbrev Env := ℕ → ℕ → ℕ

def push (v : ℕ → ℕ) (ρ : Env) : Env := fun j => Nat.casesOn j v ρ

inductive Op where
  | add | sub | mul | div | mod | eq | lt | le | and | or | log

def Op.apply (op : Op) (a b : ℕ) : ℕ :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b
  | .mod => a%b
  | .eq => if a = b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .and => if a ≠ 0 ∧ b ≠ 0 then 1 else 0
  | .or => if a ≠ 0 ∨ b ≠ 0 then 1 else 0
  | .log => Nat.log a b

/-- Closed syntax: no host-language functions, tests or cost annotations.
    `pow2` is a saturating shift; it does not generate an unbounded word.
    `tab` pushes one bounded word per iteration, newest first. -/
inductive Expr where
  | lit (n : ℕ)
  | read (port : ℕ) (idx : Expr)
  | drop (e : Expr)
  | swap (e : Expr)
  | op (f : Op) (a b : Expr)
  | pow2 (exp limit : Expr)
  | count (n body : Expr)
  | tab (n bound body idx : Expr)

/-- Extensional contents of a bounded table after `t` appends. -/
def history (body : Env → ℕ) (ρ : Env) (b : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | t+1 =>
    let prev := history body ρ b t
    fun j => Nat.casesOn j (min (body (push (fun _ => t) (push prev ρ))) b) prev

def Expr.eval : Expr → Env → ℕ
  | .lit n, _ => n
  | .read p i, ρ => ρ p (i.eval ρ)
  | .drop e, ρ => e.eval (fun j => ρ (j+1))
  | .swap e, ρ => e.eval (fun j => ρ (Equiv.swap 0 1 j))
  | .op f a b, ρ => f.apply (a.eval ρ) (b.eval ρ)
  | .pow2 e b, ρ => min (2^(e.eval ρ)) (b.eval ρ)
  | .count n body, ρ =>
    (univ.filter fun i : Fin (n.eval ρ) => body.eval (push (fun _ => i.val) ρ) ≠ 0).card
  | .tab n b body i, ρ => history body.eval ρ (b.eval ρ) (n.eval ρ) (i.eval ρ)

variable {X : Type v} {Y : Type w} {Γ : X → Env} {a b : X → ℕ} {p q : X → Prop}

/-- One finite expression must work for every point of the family. -/
def N (Γ : X → Env) (f : X → ℕ) : Prop := ∃ e : Expr, ∀ x, e.eval (Γ x) = f x

def P (Γ : X → Env) (p : X → Prop) : Prop := N Γ (fun x => if p x then 1 else 0)

def ext (Γ : X → Env) (u : X → ℕ) := fun y : Σ x, Fin (u x) => push (fun _ => y.2.val) (Γ y.1)

theorem N.congr (ha : N Γ a) (h : ∀ x, a x = b x) : N Γ b := funext h ▸ ha

theorem P.congr (hp : P Γ p) (h : ∀ x, p x ↔ q x) : P Γ q :=
  (funext fun x => propext (h x)) ▸ hp

theorem N.const (c : ℕ) : N Γ (fun _ => c) := ⟨.lit c, fun _ => rfl⟩

theorem N.read (j : ℕ) (h : N Γ a) : N Γ (fun x => Γ x j (a x)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨.read j e,fun x => congrArg (Γ x j) (he x)⟩

theorem N.pull (h : N Γ a) (f : Y → X) : N (fun y => Γ (f y)) (fun y => a (f y)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun y => he (f y)⟩

theorem P.pull (h : P Γ p) (f : Y → X) : P (fun y => Γ (f y)) (fun y => p (f y)) :=
  N.pull h f

theorem N.push (h : N Γ a) (v : X → ℕ → ℕ) : N (fun x => Exec.push (v x) (Γ x)) a := by
  obtain ⟨e,he⟩ := h
  exact ⟨.drop e,he⟩

theorem P.push (h : P Γ p) (v : X → ℕ → ℕ) : P (fun x => Exec.push (v x) (Γ x)) p := N.push h v

theorem N.up (h : N Γ a) (u : X → ℕ) : N (ext Γ u) (fun y => a y.1) :=
  (h.pull (fun y : Σ x, Fin (u x) => y.1)).push (fun y _ => y.2.val)

theorem P.up (h : P Γ p) (u : X → ℕ) : P (ext Γ u) (fun y => p y.1) := N.up h u

theorem N.idx (Γ : X → Env) (u : X → ℕ) : N (ext Γ u) (fun y => y.2.val) :=
  ⟨.read 0 (.lit 0),fun _ => rfl⟩

theorem N.op (ha : N Γ a) (hb : N Γ b) (f : Op) : N Γ (fun x => f.apply (a x) (b x)) := by
  obtain ⟨ea,hi⟩ := ha
  obtain ⟨eb,hj⟩ := hb
  exact ⟨.op f ea eb,fun x => congrArg₂ f.apply (hi x) (hj x)⟩

theorem N.add (ha : N Γ a) (hb : N Γ b) : N Γ (fun x => a x + b x) := ha.op hb .add
theorem N.sub (ha : N Γ a) (hb : N Γ b) : N Γ (fun x => a x - b x) := ha.op hb .sub
theorem N.mul (ha : N Γ a) (hb : N Γ b) : N Γ (fun x => a x * b x) := ha.op hb .mul
theorem N.div (ha : N Γ a) (hb : N Γ b) : N Γ (fun x => a x / b x) := ha.op hb .div
theorem N.mod (ha : N Γ a) (hb : N Γ b) : N Γ (fun x => a x % b x) := ha.op hb .mod
theorem N.log (ha : N Γ a) (hb : N Γ b) : N Γ (fun x => Nat.log (a x) (b x)) := ha.op hb .log

theorem N.pow2 (ha : N Γ a) (hb : N Γ b) : N Γ (fun x => min (2^a x) (b x)) := by
  obtain ⟨ea,hi⟩ := ha
  obtain ⟨eb,hj⟩ := hb
  exact ⟨.pow2 ea eb,fun x => congrArg₂ (fun i j : ℕ => min (2^i) j) (hi x) (hj x)⟩

theorem N.pow (ha : N Γ a) (k : ℕ) : N Γ (fun x => a x ^ k) := by
  induction k with
  | zero => simpa using (N.const (Γ := Γ) 1)
  | succ k ih => exact (ih.mul ha).congr fun _ => (pow_succ ..).symm

theorem N.eq (ha : N Γ a) (hb : N Γ b) : P Γ (fun x => a x = b x) := by
  refine (ha.op hb .eq).congr ?_
  intro x; simp only [Op.apply]; congr
theorem N.lt (ha : N Γ a) (hb : N Γ b) : P Γ (fun x => a x < b x) := by
  refine (ha.op hb .lt).congr ?_
  intro x; simp only [Op.apply]; congr
theorem N.le (ha : N Γ a) (hb : N Γ b) : P Γ (fun x => a x ≤ b x) := by
  refine (ha.op hb .le).congr ?_
  intro x; simp only [Op.apply]; congr

theorem P.and (hp : P Γ p) (hq : P Γ q) : P Γ (fun x => p x ∧ q x) := by
  refine (N.op hp hq .and).congr ?_
  intro x; by_cases u : p x <;> by_cases v : q x <;> simp [Op.apply,u,v]

theorem P.or (hp : P Γ p) (hq : P Γ q) : P Γ (fun x => p x ∨ q x) := by
  refine (N.op hp hq .or).congr ?_
  intro x; by_cases u : p x <;> by_cases v : q x <;> simp [Op.apply,u,v]

theorem P.not (hp : P Γ p) : P Γ (fun x => ¬p x) := by
  refine (N.eq hp (N.const 0)).congr ?_
  intro x; by_cases u : p x <;> simp [u]

theorem P.imp (hp : P Γ p) (hq : P Γ q) : P Γ (fun x => p x → q x) :=
  (hp.not.or hq).congr fun _ => imp_iff_not_or.symm

theorem P.iff (hp : P Γ p) (hq : P Γ q) : P Γ (fun x => p x ↔ q x) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

theorem P.ite (hp : P Γ p) (ha : N Γ a) (hb : N Γ b) :
    N Γ (fun x => if p x then a x else b x) := by
  refine ((N.mul hp ha).add (N.mul hp.not hb)).congr ?_
  intro x; by_cases u : p x <;> simp [u]

theorem N.count (ha : N Γ a) (r : ∀ x, Fin (a x) → Prop)
    (h : P (ext Γ a) (fun y => r y.1 y.2)) : N Γ (fun x => (univ.filter (r x)).card) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨e,he⟩ := h
  refine ⟨.count n e, fun x => ?_⟩
  rw [Expr.eval,hn]
  congr 1
  apply filter_congr
  intro i _
  have h' : e.eval (Exec.push (fun _ => i.val) (Γ x)) = if r x i then 1 else 0 := he ⟨x,i⟩
  rw [h']; split <;> simp_all only [ne_eq,one_ne_zero,not_false_eq_true,not_true_eq_false]

theorem N.ex (ha : N Γ a) (r : ∀ x, Fin (a x) → Prop)
    (h : P (ext Γ a) (fun y => r y.1 y.2)) : P Γ (fun x => ∃ i, r x i) := by
  refine ((N.const 0).lt (ha.count r h)).congr ?_
  intro x; simp [card_pos,Finset.Nonempty]

theorem N.all (ha : N Γ a) (r : ∀ x, Fin (a x) → Prop)
    (h : P (ext Γ a) (fun y => r y.1 y.2)) : P Γ (fun x => ∀ i, r x i) := by
  refine (ha.ex (fun x i => ¬r x i) h.not).not.congr ?_
  intro x; simp

def stepEnv (Γ : X → Env) (prev : X → ℕ → ℕ → ℕ) (u : X → ℕ) :=
  fun y : Σ x, Fin (u x) => push (fun _ => y.2.val) (push (prev y.1 y.2.val) (Γ y.1))

theorem N.tab {u b i : X → ℕ} (hu : N Γ u) (hb : N Γ b) (hi : N Γ i)
    (prev : X → ℕ → ℕ → ℕ) (init : ∀ x j, prev x 0 j = 0)
    (shift : ∀ x (t : Fin (u x)) j, prev x (t.val+1) (j+1) = prev x t.val j)
    (bound : ∀ x (t : Fin (u x)), prev x (t.val+1) 0 ≤ b x)
    (body : N (stepEnv Γ prev u) (fun y => prev y.1 (y.2.val+1) 0)) :
    N Γ (fun x => prev x (u x) (i x)) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨c,hc⟩ := hb
  obtain ⟨d,hd⟩ := hi
  obtain ⟨e,he⟩ := body
  refine ⟨.tab a c e d, fun x => ?_⟩
  rw [Expr.eval,ha,hc,hd]
  suffices ∀ t, t ≤ u x → history e.eval (Γ x) (b x) t = prev x t by rw [this _ le_rfl]
  intro t h
  induction t with
  | zero => exact funext fun j => (init x j).symm
  | succ t ih =>
    rw [history,ih (Nat.le_of_succ_le h)]
    funext j
    cases j with
    | zero => exact (congrArg (fun z => min z (b x)) (he ⟨x,⟨t,h⟩⟩)).trans (min_eq_left (bound x ⟨t,h⟩))
    | succ j => exact (shift x ⟨t,h⟩ j).symm

end Multi.Exec
