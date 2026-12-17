import SemanticCompression

/-! Rigidity and the independent wire orders from §3. The graph's numbering
    need only be topological. A map between ordered copies need not itself
    preserve the numbering: the conclusions below force it to be identity. -/
namespace SemanticCompression

def Label.swap : Label → Label
  | .negL => .negR
  | .negR => .negL
  | a => a

theorem Label.swap_eval (a : Label) (x y : Bool) : a.swap.eval y x = a.eval x y := by
  cases a <;> cases x <;> cases y <;> rfl

theorem Label.swap_types (a : Label) : a.swap.isB = a.isB ∧ a.swap.isP = a.isP := by
  cases a <;> exact ⟨rfl, rfl⟩

namespace GraphOrder

abbrev Wire (n s : Nat) := Sum (Fin n) (Fin s)

structure Gate (n s : Nat) where
  left : Wire n s
  right : Wire n s
  kind : Label

variable {n s : Nat}

def rename (f : Fin s → Fin s) : Wire n s → Wire n s
  | .inl i => .inl i
  | .inr j => .inr (f j)

def earlier (i : Fin s) : Wire n s → Prop
  | .inl _ => True
  | .inr j => j.val < i.val

namespace Gate

def swap (g : Gate n s) : Gate n s := ⟨g.right, g.left, g.kind.swap⟩

def order (g : Gate n s) (bit : Bool) := if bit then g.swap else g

def map (g : Gate n s) (f : Fin s → Fin s) : Gate n s :=
  ⟨rename f g.left, rename f g.right, g.kind⟩

theorem swap_swap (g : Gate n s) : g.swap.swap = g := by
  cases g with
  | mk l r a => cases a <;> rfl

theorem map_order (g : Gate n s) (f : Fin s → Fin s) (b : Bool) :
    (g.order b).map f = (g.map f).order b := by cases b <;> rfl

theorem order_inj (g : Gate n s) (hd : g.left ≠ g.right) {a b : Bool}
    (h : g.order a = g.order b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (hd (congrArg Gate.left h))
  · exact False.elim (hd (congrArg Gate.right h))
  · rfl

theorem order_eq {g h : Gate n s} {a b : Bool} (eq : g.order a = h.order b) :
    g = h ∨ g = h.swap := by
  cases a <;> cases b
  · exact Or.inl eq
  · exact Or.inr eq
  · exact Or.inr ((swap_swap g).symm.trans (congrArg swap eq))
  · exact Or.inl ((swap_swap g).symm.trans ((congrArg swap eq).trans (swap_swap h)))

end Gate

/-- Distinct predecessors and no duplicated typed unordered pair. The output
    and liveness are not needed for this part of the rigidity argument. -/
structure Reduced (n s : Nat) where
  gate : Fin s → Gate n s
  topo : ∀ i, earlier i (gate i).left ∧ earlier i (gate i).right
  distinct : ∀ i, (gate i).left ≠ (gate i).right
  unique : ∀ i j, gate i = gate j ∨ gate i = (gate j).swap → i = j

namespace Reduced

/-- A map fixes input names and takes each typed ordered pair to the
    corresponding ordered pair at its image. Bijectivity is unnecessary. -/
def Preserves (g : Reduced n s) (a b : Fin s → Bool) (f : Fin s → Fin s) :=
  ∀ i, ((g.gate i).order (a i)).map f = (g.gate (f i)).order (b (f i))

theorem rigid (g : Reduced n s) {a b : Fin s → Bool} {f : Fin s → Fin s}
    (h : g.Preserves a b f) : ∀ i, f i = i := by
  have fixed (k : Nat) : ∀ i : Fin s, i.val = k → f i = i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      have prev (w : Wire n s) (hw : earlier i w) : rename f w = w := by
        cases w with
        | inl => rfl
        | inr j =>
          change j.val < i.val at hw
          rw [rename, ih j.val (by omega) j rfl]
      have mapped : (g.gate i).map f = g.gate i := by
        rw [Gate.map, prev _ (g.topo i).1, prev _ (g.topo i).2]
      have step := h i
      rw [Gate.map_order, mapped] at step
      exact (g.unique _ _ (Gate.order_eq step)).symm
  exact fun i => fixed i.val i rfl

theorem same_order (g : Reduced n s) {a b : Fin s → Bool} {f : Fin s → Fin s}
    (h : g.Preserves a b f) : a = b := by
  have hf : f = id := funext (g.rigid h)
  subst f
  funext i
  have e := h i
  have named : ∀ w : Wire n s, rename id w = w := by intro w; cases w <;> rfl
  have unchanged (x : Gate n s) : x.map id = x := by rw [Gate.map, named, named]
  rw [unchanged] at e
  exact Gate.order_inj _ (g.distinct i) e

end Reduced

private def push (b : Bool) (a : Fin s → Bool) : Fin (s+1) → Bool := Fin.cases b a

def orders : (s : Nat) → List (Fin s → Bool)
  | 0 => [Fin.elim0]
  | s+1 => (orders s).map (push false) ++ (orders s).map (push true)

private theorem orders_length (s : Nat) : (orders s).length = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [orders, ih, Nat.pow_succ, Nat.mul_two]

private theorem orders_complete (s : Nat) (a : Fin s → Bool) : a ∈ orders s := by
  induction s with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ s ih =>
    let tail := fun i : Fin s => a i.succ
    have eq : push (a 0) tail = a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [push, tail]
    rw [orders, List.mem_append, List.mem_map, List.mem_map]
    cases h : a 0 <;> rw [h] at eq
    · exact Or.inl ⟨tail, ih tail, eq⟩
    · exact Or.inr ⟨tail, ih tail, eq⟩

private theorem orders_nodup (s : Nat) : (orders s).Nodup := by
  induction s with
  | zero => simp [orders]
  | succ s ih =>
    have inj (b : Bool) : ((orders s).map (push b)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ ih
      intro x y h e
      apply h
      funext i
      simpa [push] using congrFun e i.succ
    rw [orders, List.nodup_append]
    refine ⟨inj _, inj _, ?_⟩
    intro x hx y hy eq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    have := congrFun eq 0
    simp [push] at this

/-- Exactly `2^s` orientation choices, pairwise inequivalent even if any
    renaming of gates fixing the named inputs is allowed. -/
theorem distinct_orders (g : Reduced n s) :
    (orders s).length = 2^s ∧ (∀ a, a ∈ orders s) ∧
    (orders s).Pairwise (fun a b => ∀ f, ¬g.Preserves a b f) := by
  refine ⟨orders_length s, orders_complete s, ?_⟩
  exact List.Pairwise.imp (fun ne _ h => ne (g.same_order h)) (orders_nodup s)

end GraphOrder
end SemanticCompression
