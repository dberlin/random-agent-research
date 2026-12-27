module

public import LevelOne

/-! Cutting an actual binary tree into blocks. A fragment is an ordinary formula with
an optional positive input port. The bottom-up construction retains a top fragment
until it overflows, or two ports meet. Its potential charges two blocks to each
live port, so the count does not depend on the height of the tree. -/

@[expose] public section
namespace LevelOne.Inf
noncomputable section
variable {n : ℕ}

inductive Frag (n : ℕ) where
  | port
  | lit (i : Fin n) (p : Bool)
  | gate (g : Bool) (u v : Frag n)

namespace Frag

def tree : Formula n → Frag n
  | .lit i p => lit i p
  | .conj u v => gate true (tree u) (tree v)
  | .disj u v => gate false (tree u) (tree v)

def op (g x y : Bool) := if g then x && y else x || y

def run : Frag n → Cube n → Bool → Bool
  | port, _, b => b
  | lit i p, x, _ => x i == p
  | gate g u v, x, b => op g (u.run x b) (v.run x b)

def size : Frag n → ℕ
  | port => 0
  | lit _ _ => 1
  | gate _ u v => u.size + v.size

def ports : Frag n → ℕ
  | port => 1
  | lit _ _ => 0
  | gate _ u v => u.ports + v.ports

def occ (i : Fin n) : Frag n → ℕ
  | port => 0
  | lit j _ => if i = j then 1 else 0
  | gate _ u v => occ i u + occ i v

def plug : Frag n → Frag n → Frag n
  | port, t => t
  | lit i p, _ => lit i p
  | gate g u v, t => gate g (u.plug t) (v.plug t)

@[simp] theorem tree_run (f : Formula n) (x : Cube n) (b : Bool) :
    (tree f).run x b = f.eval x := by
  induction f <;> simp [tree, run, op, Formula.eval, *]

@[simp] theorem tree_size (f : Formula n) : (tree f).size = f.leaves := by
  induction f <;> simp [tree, size, Formula.leaves, *]

@[simp] theorem tree_occ (f : Formula n) (i : Fin n) : occ i (tree f) = f.reads i := by
  induction f <;> simp [tree, occ, Formula.reads, *]

@[simp] theorem tree_ports (f : Formula n) : (tree f).ports = 0 := by
  induction f <;> simp [tree, ports, *]

@[simp] theorem plug_port (u : Frag n) : u.plug port = u := by
  induction u <;> simp [plug, *]

theorem closed (u t : Frag n) (h : u.ports = 0) : u.plug t = u := by
  induction u with
  | port => simp [ports] at h
  | lit => rfl
  | gate g u v hu hv =>
    simp only [ports, Nat.add_eq_zero_iff] at h
    rw [plug, hu h.1, hv h.2]

theorem run_plug (u t : Frag n) (x : Cube n) (b : Bool) :
    (u.plug t).run x b = u.run x (t.run x b) := by
  induction u <;> simp [run, plug, *]

theorem occ_plug (i : Fin n) (u t : Frag n) :
    occ i (u.plug t) = occ i u + u.ports * occ i t := by
  induction u <;> simp [occ, plug, ports, *, add_mul]
  omega

theorem size_plug (u t : Frag n) : (u.plug t).size = u.size + u.ports * t.size := by
  induction u <;> simp [size, plug, ports, *, add_mul]
  omega

theorem empty_eq_port (u : Frag n) (hz : u.size = 0) (hp : u.ports ≤ 1) : u = port := by
  induction u with
  | port => rfl
  | lit => simp [size] at hz
  | gate g u v hu hv =>
    simp only [size, Nat.add_eq_zero_iff] at hz
    rw [ports] at hp
    rw [hu hz.1 (by omega), hv hz.2 (by omega)] at hp
    simp [ports] at hp

/-- `L` lists the leaf-bearing components, with multiplicity. A `cut` keeps
the binary gate itself as a separate, zero-cost component. -/
inductive Partition (s : ℝ) : Frag n → List (Frag n) → Prop where
  | wire : Partition s port []
  | cut {u v L K} (g : Bool) : Partition s u L → Partition s v K →
      Partition s (gate g u v) (L ++ K)
  | block {u t L} : 0 < u.size → (u.size : ℝ) ≤ s → u.ports ≤ 1 →
      (u.ports = 0 → t = port ∧ L = []) → Partition s t L → Partition s (u.plug t) (u :: L)

variable {s : ℝ} {u v t : Frag n} {L K : List (Frag n)}

/-- The residual fragment `a` sits above the already cut subtree `t`. -/
private structure OpenCut (s : ℝ) (u a t : Frag n) (L : List (Frag n)) : Prop where
  eqn : u = a.plug t
  small : (a.size : ℝ) ≤ s
  one : a.ports ≤ 1
  clear : a.ports = 0 → t = port ∧ L = []
  lower : Partition s t L
  charge : (L.length : ℝ) * s + 2 * a.ports * s + 4 * a.size ≤
    4 * (u.size : ℝ) + 2 * u.ports * s

private theorem finish {a : Frag n} (h : OpenCut s u a t L) :
    ∃ K, Partition s u K ∧ K.length ≤ L.length + 1 := by
  rw [h.eqn]
  by_cases hz : a.size = 0
  · rw [empty_eq_port a hz h.one, plug]
    exact ⟨L, h.lower, by omega⟩
  exact ⟨a :: L, .block (Nat.pos_of_ne_zero hz) h.small h.one h.clear h.lower, le_rfl⟩

private theorem residual (hs : 1 ≤ s) (w : Frag n) :
    ∃ a t L, OpenCut s w a t L := by
  have hs0 : 0 ≤ s := by linarith
  induction w with
  | port => exact ⟨port, port, [], rfl, by simpa [size], le_rfl, by simp [ports],
      .wire, by simp [size, ports]⟩
  | lit i p => exact ⟨lit i p, port, [], rfl, by simpa [size], by simp [ports],
      by simp, .wire, by simp [size, ports]⟩
  | gate g u v hu hv =>
    obtain ⟨a, t, L, A⟩ := hu
    obtain ⟨b, w, K, B⟩ := hv
    have charge := add_le_add A.charge B.charge
    by_cases ok : (a.size : ℝ) + b.size ≤ s ∧ a.ports + b.ports ≤ 1
    · by_cases ha : a.ports = 0
      · obtain ⟨rfl, rfl⟩ := A.clear ha
        refine ⟨gate g a b, w, K, ?_, ?_, ok.2, ?_, B.lower, ?_⟩
        · rw [A.eqn, B.eqn, plug, plug_port, closed a w ha]
        · simpa only [size, Nat.cast_add] using ok.1
        · intro h; rw [ports] at h; exact B.clear (by omega)
        · simp only [size, ports, List.length_nil, Nat.cast_add, Nat.cast_zero] at charge ⊢
          linarith
      · have hb : b.ports = 0 := by omega
        obtain ⟨rfl, rfl⟩ := B.clear hb
        refine ⟨gate g a b, t, L, ?_, ?_, ok.2, ?_, A.lower, ?_⟩
        · rw [A.eqn, B.eqn, plug, plug_port, closed b t hb]
        · simpa only [size, Nat.cast_add] using ok.1
        · intro h; rw [ports] at h; exact A.clear (by omega)
        · simp only [size, ports, List.length_nil, Nat.cast_add, Nat.cast_zero] at charge ⊢
          linarith
    · obtain ⟨P, hP, p⟩ := finish A
      obtain ⟨Q, hQ, q⟩ := finish B
      refine ⟨port, gate g u v, P ++ Q, rfl, by simpa [size], le_rfl,
        by simp [ports], .cut g hP hQ, ?_⟩
      have pc : (P.length : ℝ) ≤ L.length + 1 := by exact_mod_cast p
      have qc : (Q.length : ℝ) ≤ K.length + 1 := by exact_mod_cast q
      have pay : 4 * s ≤ 2 * (a.ports : ℝ) * s + 2 * b.ports * s + 4 * a.size + 4 * b.size := by
        by_cases h : a.ports + b.ports ≤ 1
        · have : s < (a.size : ℝ) + b.size := lt_of_not_ge fun e => ok ⟨e, h⟩
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a.ports) hs0,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) b.ports) hs0]
        · have : (2 : ℝ) ≤ a.ports + (b.ports : ℝ) := by exact_mod_cast (show 2 ≤ a.ports + b.ports by omega)
          linarith [mul_le_mul_of_nonneg_right this hs0, Nat.cast_nonneg (α := ℝ) a.size,
            Nat.cast_nonneg (α := ℝ) b.size]
      simp only [size, ports, List.length_append, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_right pc hs0, mul_le_mul_of_nonneg_right qc hs0]

/-- A genuine one-scale cut, usable recursively even when a block already has a port. -/
theorem decompose (hs : 1 ≤ s) (u : Frag n) (hp : u.ports ≤ 1) :
    ∃ L, Partition s u L ∧ (L.length : ℝ) * s ≤ s + 4 * u.size := by
  obtain ⟨a, t, K, A⟩ := residual hs u
  obtain ⟨P, hP, p⟩ := finish A
  refine ⟨P, hP, ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have pc : (P.length : ℝ) ≤ K.length + 1 := by exact_mod_cast p
  by_cases h : a.ports = 0
  · obtain ⟨_, hk⟩ := A.clear h
    simp only [hk, List.length_nil, Nat.cast_zero] at pc
    linarith [mul_le_mul_of_nonneg_right pc hs0, Nat.cast_nonneg (α := ℝ) u.size]
  have hp' : (u.ports : ℝ) ≤ a.ports := by exact_mod_cast (show u.ports ≤ a.ports by omega)
  linarith [A.charge, mul_le_mul_of_nonneg_right pc hs0,
    mul_le_mul_of_nonneg_right hp' hs0, Nat.cast_nonneg (α := ℝ) a.size]

/-- Additive aggregation with repetitions (distinct components need not have distinct labels). -/
def mass {α : Type} [AddMonoid α] (w : Frag n → α) (L : List (Frag n)) := (L.map w).sum

@[simp] theorem mass_nil {α : Type} [AddMonoid α] (w : Frag n → α) : mass w [] = 0 := rfl
@[simp] theorem mass_cons {α : Type} [AddMonoid α] (w : Frag n → α) :
    mass w (u :: L) = w u + mass w L := by simp [mass]
@[simp] theorem mass_append {α : Type} [AddMonoid α] (w : Frag n → α) :
    mass w (L ++ K) = mass w L + mass w K := by simp [mass]

theorem Partition.valid (h : Partition s u L) :
    ∀ a ∈ L, 0 < a.size ∧ (a.size : ℝ) ≤ s ∧ a.ports ≤ 1 := by
  induction h with
  | wire => simp
  | cut g _ _ ha hb =>
    intro a h; rcases List.mem_append.mp h with h | h
    · exact ha a h
    · exact hb a h
  | block hp hs ho _ _ ih =>
    intro a h; rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hp, hs, ho⟩
    · exact ih a h

theorem Partition.size_eq (h : Partition s u L) : mass size L = u.size := by
  induction h with
  | wire => rfl
  | cut g _ _ ha hb => simp only [mass_append, size, ha, hb]
  | @block a t L _ _ ho hc _ ih =>
    rw [mass_cons, size_plug, ih]
    by_cases ha : a.ports = 0
    · simp [ha, (hc ha).1, size]
    · simp [show a.ports = 1 by omega]

theorem Partition.occ_eq (h : Partition s u L) (i : Fin n) : mass (occ i) L = occ i u := by
  induction h with
  | wire => rfl
  | cut g _ _ ha hb => simp only [mass_append, occ, ha, hb]
  | @block a t L _ _ ho hc _ ih =>
    rw [mass_cons, occ_plug, ih]
    by_cases ha : a.ports = 0
    · simp [ha, (hc ha).1, occ]
    · simp [show a.ports = 1 by omega]

def used (i : Fin n) (u : Frag n) : ℕ := if occ i u = 0 then 0 else 1

theorem count_range (i : Fin n) (L : List (Frag n)) :
    mass (used i) L ≤ mass (occ i) L ∧ (mass (used i) L = 0 ↔ mass (occ i) L = 0) := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [mass_cons, used] at *; split <;> omega

theorem Partition.increase (h : Partition s u L) (i : Fin n) : used i u ≤ mass (used i) L := by
  have := count_range i L
  rw [h.occ_eq] at this
  rw [used]; split <;> omega

theorem Partition.detect (h : Partition s u L) (x y : Cube n) (b : Bool)
    (hne : u.run x b ≠ u.run y b) : ∃ a ∈ L, ∃ d, a.run x d ≠ a.run y d := by
  induction h with
  | wire => exact (hne rfl).elim
  | @cut u v L K g _ _ ha hb =>
    by_cases h : u.run x b = u.run y b
    · obtain ⟨a, hm, hd⟩ := hb (by intro e; apply hne; rw [run, run, h, e])
      exact ⟨a, List.mem_append_right _ hm, hd⟩
    · obtain ⟨a, hm, hd⟩ := ha h
      exact ⟨a, List.mem_append_left _ hm, hd⟩
  | @block a t L _ _ _ _ _ ih =>
    by_cases h : t.run x b = t.run y b
    · refine ⟨a, List.mem_cons_self .., t.run y b, ?_⟩
      rwa [run_plug, run_plug, h] at hne
    obtain ⟨v, hm, hd⟩ := ih h
    exact ⟨v, List.mem_cons_of_mem _ hm, hd⟩

end Frag
end
end LevelOne.Inf
