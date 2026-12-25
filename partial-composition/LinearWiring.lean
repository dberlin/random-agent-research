module
public import LinearNet
public import LinearChoices
public import LinearPlan

@[expose] public section
namespace PartialComposition.Secret.Linear

namespace Wiring

variable {N t r i : ℕ} {l : List ℕ}

abbrev Row (N r : ℕ) := Fin r × Group N × Bool
abbrev Pattern (N r : ℕ) := Fin r × (Group N → Bool)

def rows (N r : ℕ) : Fin (r * (groups N * 2)) ≃ Row N r :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)))

def patterns (N r : ℕ) : Fin (r * 2^groups N) ≃ Pattern N r :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (word (groups N)))

/-- Each input address decodes uniquely into a slot, group and symbol. -/
def first (N t r : ℕ) (y : Row N r) (j : Fin (r * (groups N * alphabet t))) : Bool :=
  let a := (flatten N t r).symm j
  decide ((a.1.1, a.2.1, (halves t a.2.2).1) = y)

def middle (z : Pattern N r) (y : Row N r) : Bool :=
  decide ((z.1, y.2.1, z.2 y.2.1) = y)

def last (j : Fin i) (z : Pattern N r) : Bool :=
  decide (reader N z.2 = Fin.ofNat (2^labels N) (j.val + 1))

def stage (N t r : ℕ) (tail : Net (Fin i)) : Net (Fin (r * (groups N * alphabet t))) :=
  Net.layer false (rows N r) (first N t r)
    (Net.layer true (patterns N r) middle (Net.layer false (Equiv.refl _) last tail))

def build (N : ℕ) : (l : List ℕ) → Net (Fin (inputs N l))
  | [] => Net.ports fun b => (⟨b.toNat, b.toNat_lt⟩ : Fin 2)
  | t :: l => stage N t (weight (bits N) l) (build N l)

/-- Extra inputs do not occur in any test. The extra layer has singleton fan-in
    on every address in the scheduled input range. -/
def padded (N : ℕ) (l : List ℕ) : Net (Fin N) :=
  Net.layer false (Equiv.refl _) (fun i j => decide (i.val = j.val)) (build N l)

open scoped Classical in
private theorem first_spec (x : ℕ → Bool) (a : Fin r) (g : Group N) (u : Bool) :
    anyGate (fun y j => first N t r y j = true) (fun j => x j.val) (a,g,u) = true ↔
      ∃ b : Letter t, (halves t b).1 = u ∧ x (flatten N t r ((a,()),g,b)).val = true := by
  simp only [anyGate, decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,hj⟩
    obtain ⟨⟨⟨a',_⟩,g',b⟩,rfl⟩ := (flatten N t r).surjective j
    simp only [first, Equiv.symm_apply_apply, decide_eq_true_eq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,hb⟩ := h
    exact ⟨b,hb,hj⟩
  · rintro ⟨b,hb,hx⟩
    exact ⟨flatten N t r ((a,()),g,b), by simp [first, hb], hx⟩

private theorem middle_spec (x : Cube (Row N r)) (a : Fin r) (b : Group N → Bool) :
    allGate (fun z y => middle z y = true) x (a,b) = true ↔
      ∀ g, x (a,g,b g) = true := by
  simp only [allGate, decide_eq_true_eq, middle]
  constructor
  · exact fun h g => h _ rfl
  · intro h y hy
    exact (congrArg x hy).symm.trans (h y.2.1)

private theorem stage_eval (tail : Net (Fin (inputs N l))) (t : ℕ) (x : ℕ → Bool) (s : Bool) :
    (stage N t (weight (bits N) l) tail).eval (fun j => x j.val) s ↔
      tail.eval (fun j => project N t l x j.val) s := by
  let r := weight (bits N) l
  let low := anyGate (fun y j => first N t r y j = true) (fun j => x j.val)
  let mid := allGate (fun z y => middle z y = true) low
  have eq : anyGate (fun (j : Fin (inputs N l)) (z : Pattern N r) => last j z = true) mid =
      (fun j => project N t l x j.val) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [anyGate, project, decide_eq_true_eq]
    simp only [Prod.exists, last, decide_eq_true_eq, mid, middle_spec, low, first_spec, r]
  change tail.eval (anyGate (fun j (z : Pattern N r) => last j z = true) mid) s ↔ _
  rw [eq]

theorem build_eval (v : Valid N) (l : List ℕ) (x : ℕ → Bool) (s : Bool) :
    (build N l).eval (fun j => x j.val) s ↔ accepted v l x s := by
  induction l generalizing x with
  | nil =>
    change x s.toNat = true ↔ ∃ c : Bool, c = s ∧ ∀ _ : Unit, x c.toNat = true
    simp
  | cons t l ih =>
    exact (stage_eval (N:=N) (l:=l) (build N l) t x s).trans
      ((ih _).trans (accepted_step v t l x s).symm)

/-- Agreement on every input, including no match or multiple matches. -/
theorem padded_eval {P : Printed N} (a : Access N l P) (v : Valid N) :
    (padded N l).eval = Outputs P.family := by
  funext x s
  apply propext
  classical
  let y : ℕ → Bool := fun i => decide (∃ j : Fin N, i = j.val ∧ x j = true)
  have e : (fun j : Fin N => y j.val) = x := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [y, Fin.val_inj]
  have p : anyGate (fun (i : Fin (inputs N l)) (j : Fin N) => decide (i.val = j.val) = true) x =
      fun i => y i.val := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [anyGate, y, decide_eq_true_eq]
  change (build N l).eval (anyGate (fun i (j : Fin N) => decide (i.val = j.val) = true) x) s ↔ _
  rw [p, build_eval v, a.accepted_iff, e]

theorem build_bounds (large : 16 ≤ depth N) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    (build N l).depth = 3*l.length ∧ (build N l).width ≤ N^2054 := by
  induction l with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons t l ih =>
    obtain ⟨d,w⟩ := ih fit.tail.1 chain.tail
    obtain ⟨small,mid,large'⟩ := circuit_width large fit chain
    constructor
    · simp only [build, stage, Net.depth, List.length_cons, d, Nat.mul_succ]
    · exact Nat.max_le.mpr ⟨small,Nat.max_le.mpr ⟨mid,Nat.max_le.mpr ⟨large',w⟩⟩⟩

theorem padded_bounds (large : 16 ≤ depth N) :
    (padded N (plan N)).depth ≤ 3*(1+4*(depth N+1))+1 ∧
    (padded N (plan N)).width ≤ N^2054 := by
  obtain ⟨_, len, _, _, chain, total, _⟩ := plan_spec large
  have fit : Fits N (plan N) := total.le
  obtain ⟨d,w⟩ := build_bounds large fit chain
  have n : 0 < N := by have := base_size large; omega
  have le : 6 ≤ (2054 : ℕ) := by decide
  have size : N^6 ≤ N^2054 := by
    generalize 2054 = e at le ⊢
    exact Nat.pow_le_pow_right n le
  refine ⟨?_,Nat.max_le.mpr ⟨(input_bound large fit chain).trans size,w⟩⟩
  exact Nat.succ_le_succ (d.le.trans (Nat.mul_le_mul_left 3 len))

end Wiring

/-- A single dense two-output circuit built from N alone. -/
def numericalCircuit (N : ℕ) := (Wiring.padded N (plan N)).emit (Equiv.refl _)

theorem numerical_circuit {N : ℕ} {P : Printed N} (a : Access N (plan N) P) (v : Valid N)
    (large : 16 ≤ depth N) :
    (numericalCircuit N).entries ≤ (3*(1+4*(depth N+1))+1) * (N^2054)^2 ∧
    ∀ x b, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x := by
  obtain ⟨d,w⟩ := Wiring.padded_bounds large
  have size : N ≤ N^2054 := by
    have pos : 0 < (2054 : ℕ) := by decide
    generalize 2054 = e at pos ⊢
    exact Nat.le_self_pow pos.ne' N
  let c := Wiring.padded N (plan N)
  refine ⟨(c.entries_emit_le (Equiv.refl _) size w).trans (Nat.mul_le_mul_right _ d), ?_⟩
  intro x b
  exact (c.eval_emit (Equiv.refl _) x b).trans (by rw [show c.eval = _ from Wiring.padded_eval a v]; rfl)

#check Wiring.padded_eval
#print axioms Wiring.padded_eval
#check Wiring.padded_bounds
#print axioms Wiring.padded_bounds
#check numerical_circuit
#print axioms numerical_circuit
end PartialComposition.Secret.Linear
