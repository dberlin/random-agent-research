module

public import QueryTail
public import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Multi.TwistedLadder
open Finset Classical Multi.ParityEdges Multi.QueryTail

/-! ### Parameters for the Theorem 12 twisted-ladder family -/

/-- Parameters `(r, eta, d)` of Theorem 12 (`Paper.typ`, lines 460–485):
    `eta ∈ {0, 1}`, `e = min eta d`, `D = d - e`, `t = D / 2`, `h = D - 2 * t`,
    `R = r - 3 * t - 2 * h ≥ 2`, `b = 2 * R ≥ 4`, and `n = 4 * r + 6 * eta`. -/
structure Params where
  r : ℕ
  eta : ℕ
  d : ℕ
  heta : eta ≤ 1
  hd : 3 * ((d - min eta d) / 2) + 2 * ((d - min eta d) - 2 * ((d - min eta d) / 2)) + 2 ≤ r

namespace Params

def e (P : Params) : ℕ := min P.eta P.d
def D (P : Params) : ℕ := P.d - P.e
def t (P : Params) : ℕ := P.D / 2
def h (P : Params) : ℕ := P.D - 2 * P.t
def R (P : Params) : ℕ := P.r - 3 * P.t - 2 * P.h
def b (P : Params) : ℕ := 2 * P.R
def n (P : Params) : ℕ := 4 * P.r + 6 * P.eta
def chainLen (P : Params) : ℕ := 6 * P.eta + 12 * P.t + 8 * P.h

theorem e_le_eta (P : Params) : P.e ≤ P.eta := Nat.min_le_left _ _
theorem e_le_d (P : Params) : P.e ≤ P.d := Nat.min_le_right _ _
theorem e_le_one (P : Params) : P.e ≤ 1 := P.e_le_eta.trans P.heta
theorem h_le_one (P : Params) : P.h ≤ 1 := by unfold h t; omega
theorem two_t_add_h (P : Params) : 2 * P.t + P.h = P.D := by unfold h t; omega
theorem e_add_two_t_add_h (P : Params) : P.e + 2 * P.t + P.h = P.d := by
  have h1 := P.e_le_d
  have h2 := P.two_t_add_h
  unfold D at h2
  omega
theorem R_ge_two (P : Params) : 2 ≤ P.R := by
  have := P.hd
  dsimp only [R, t, h, D, e] at *
  omega
theorem three_t_add_two_h_add_R (P : Params) : 3 * P.t + 2 * P.h + P.R = P.r := by
  have := P.hd
  dsimp only [R, t, h, D, e] at *
  omega
theorem b_ge_four (P : Params) : 4 ≤ P.b := by have := P.R_ge_two; unfold b; omega
theorem b_pos (P : Params) : 0 < P.b := by have := P.b_ge_four; omega
theorem b_even (P : Params) : P.b % 2 = 0 := by unfold b; omega
theorem n_eq (P : Params) : P.n = 2 * P.b + P.chainLen := by
  have := P.three_t_add_two_h_add_R; unfold n b chainLen; omega
theorem n_div_two (P : Params) : P.n / 2 = 2 * P.r + 3 * P.eta := by unfold n; omega
theorem indep_sum_eq (P : Params) :
    P.b + (3 * P.eta - P.e) + 4 * P.t + 3 * P.h = P.n / 2 - P.d := by
  have h1 := P.e_le_eta
  have h2 := P.e_add_two_t_add_h
  have h3 := P.three_t_add_two_h_add_R
  have h4 := P.n_div_two
  unfold b; omega
theorem indep_pos (P : Params) : 4 ≤ P.n / 2 - P.d := by
  have := P.indep_sum_eq; have := P.b_ge_four; omega
theorem chainLen_ge_six (P : Params) (hpos : 0 < P.chainLen) : 6 ≤ P.chainLen := by
  unfold chainLen at *
  rcases Nat.eq_zero_or_pos P.eta with h1 | h1 <;>
    rcases Nat.eq_zero_or_pos P.t with h2 | h2 <;>
    rcases Nat.eq_zero_or_pos P.h with h3 | h3 <;> omega

end Params

/-! ### Vertices, internal chain, and 4-colouring -/

/-- Internal vertices inserted on the B–A edge of rung `0`:
    the optional 6-vertex gadget, `t` triangle groups (12 vertices each),
    and `h` diamond pairs (8 vertices each). -/
inductive Internal (P : Params) where
  | six (k : Fin P.eta) (p : Fin 6) : Internal P
  | tri (g : Fin P.t) (p : Fin 12) : Internal P
  | dia (g : Fin P.h) (p : Fin 8) : Internal P
  deriving DecidableEq

/-- Vertices of the twisted ladder `twistedLadder P x`. -/
inductive Vertex (P : Params) where
  | rung (i : Fin P.b) (s : Bool) : Vertex P
  | int (w : Internal P) : Vertex P
  deriving DecidableEq

def internalEquiv (P : Params) :
    Internal P ≃ (Fin P.eta × Fin 6) ⊕ (Fin P.t × Fin 12) ⊕ (Fin P.h × Fin 8) where
  toFun
    | .six k p => .inl (k, p)
    | .tri g p => .inr (.inl (g, p))
    | .dia g p => .inr (.inr (g, p))
  invFun
    | .inl (k, p) => .six k p
    | .inr (.inl (g, p)) => .tri g p
    | .inr (.inr (g, p)) => .dia g p
  left_inv := by rintro (⟨k, p⟩ | ⟨g, p⟩ | ⟨g, p⟩) <;> rfl
  right_inv := by rintro (⟨k, p⟩ | ⟨g, p⟩ | ⟨g, p⟩) <;> rfl

instance (P : Params) : Fintype (Internal P) :=
  Fintype.ofEquiv _ (internalEquiv P).symm

def vertexEquiv (P : Params) :
    Vertex P ≃ (Fin P.b × Bool) ⊕ Internal P where
  toFun
    | .rung i s => .inl (i, s)
    | .int w => .inr w
  invFun
    | .inl (i, s) => .rung i s
    | .inr w => .int w
  left_inv := by rintro (⟨i, s⟩ | w) <;> rfl
  right_inv := by rintro (⟨i, s⟩ | w) <;> rfl

instance (P : Params) : Fintype (Vertex P) :=
  Fintype.ofEquiv _ (vertexEquiv P).symm

theorem card_internal (P : Params) : Fintype.card (Internal P) = P.chainLen := by
  rw [Fintype.card_congr (internalEquiv P)]
  simp [Params.chainLen, Fintype.card_sum, Fintype.card_prod]
  ring

theorem card_vertex (P : Params) : Fintype.card (Vertex P) = P.n := by
  rw [Fintype.card_congr (vertexEquiv P)]
  simp [Fintype.card_sum, Fintype.card_prod, card_internal, P.n_eq]
  ring

/-- Cyclic successor and predecessor on the `b` ladder rungs. -/
def nextRung (P : Params) (i : Fin P.b) : Fin P.b :=
  ⟨(i.val + 1) % P.b, Nat.mod_lt _ P.b_pos⟩

def prevRung (P : Params) (i : Fin P.b) : Fin P.b :=
  ⟨(i.val + P.b - 1) % P.b, Nat.mod_lt _ P.b_pos⟩

theorem nextRung_prevRung (P : Params) (i : Fin P.b) :
    nextRung P (prevRung P i) = i := by
  apply Fin.ext
  simp only [nextRung, prevRung]
  have hi := i.isLt
  have hb := P.b_ge_four
  by_cases h0 : i.val = 0
  · simp [h0, Nat.sub_add_cancel (by omega : 1 ≤ P.b)]
  · have h1 : (i.val + P.b - 1) % P.b = i.val - 1 := by
      have : i.val + P.b - 1 = (i.val - 1) + P.b := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

theorem prevRung_nextRung (P : Params) (i : Fin P.b) :
    prevRung P (nextRung P i) = i := by
  apply Fin.ext
  simp only [nextRung, prevRung]
  have hi := i.isLt
  have hb := P.b_ge_four
  by_cases hlast : i.val + 1 = P.b
  · have h1 : (i.val + 1) % P.b = 0 := by rw [hlast, Nat.mod_self]
    rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (i.val + 1) % P.b = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.val + 1 + P.b - 1 = i.val + P.b := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

def nextRungEquiv (P : Params) : Fin P.b ≃ Fin P.b where
  toFun := nextRung P
  invFun := prevRung P
  left_inv := prevRung_nextRung P
  right_inv := nextRung_prevRung P

theorem nextRung_ne_self (P : Params) (i : Fin P.b) : nextRung P i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextRung] at hv
  have hi := i.isLt; have hb := P.b_ge_four
  by_cases hlast : i.val + 1 = P.b
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem prevRung_ne_self (P : Params) (i : Fin P.b) : prevRung P i ≠ i := by
  intro h
  have := congrArg (nextRung P) h
  rw [nextRung_prevRung] at this
  exact nextRung_ne_self P i this.symm

theorem nextRung_ne_prevRung (P : Params) (i : Fin P.b) : nextRung P i ≠ prevRung P i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextRung, prevRung] at hv
  have hi := i.isLt; have hb := P.b_ge_four
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    simp only [Nat.zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have hprev : (i.val + P.b - 1) % P.b = i.val - 1 := by
      have : i.val + P.b - 1 = (i.val - 1) + P.b := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev] at hv
    by_cases hlast : i.val + 1 = P.b
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Linear chain position of an internal vertex (`0 .. chainLen - 1`). -/
def toChain (P : Params) : Internal P → Fin P.chainLen
  | .six k p => ⟨6 * k.val + p.val, by unfold Params.chainLen; omega⟩
  | .tri g p => ⟨6 * P.eta + 12 * g.val + p.val, by unfold Params.chainLen; omega⟩
  | .dia g p => ⟨6 * P.eta + 12 * P.t + 8 * g.val + p.val, by unfold Params.chainLen; omega⟩

/-- Inverse of `toChain`. -/
def fromChain (P : Params) (m : Fin P.chainLen) : Internal P :=
  if h1 : m.val < 6 * P.eta then
    .six ⟨m.val / 6, by omega⟩ ⟨m.val % 6, Nat.mod_lt _ (by decide)⟩
  else if h2 : m.val < 6 * P.eta + 12 * P.t then
    .tri ⟨(m.val - 6 * P.eta) / 12, by omega⟩ ⟨(m.val - 6 * P.eta) % 12, Nat.mod_lt _ (by decide)⟩
  else
    .dia ⟨(m.val - (6 * P.eta + 12 * P.t)) / 8, by have := m.isLt; unfold Params.chainLen at this; omega⟩
         ⟨(m.val - (6 * P.eta + 12 * P.t)) % 8, Nat.mod_lt _ (by decide)⟩

theorem toChain_fromChain (P : Params) (m : Fin P.chainLen) :
    toChain P (fromChain P m) = m := by
  apply Fin.ext
  unfold fromChain
  split_ifs with h1 h2
  · simp only [toChain]; omega
  · simp only [toChain]; omega
  · simp only [toChain]; have := m.isLt; unfold Params.chainLen at this; omega

theorem fromChain_toChain (P : Params) (w : Internal P) :
    fromChain P (toChain P w) = w := by
  cases w with
  | six k p =>
    unfold toChain fromChain
    have h1 : 6 * k.val + p.val < 6 * P.eta := by omega
    rw [dite_eq_left h1]
    congr 1 <;> (apply Fin.ext; dsimp; omega)
  | tri g p =>
    unfold toChain fromChain
    have h1 : ¬ (6 * P.eta + 12 * g.val + p.val < 6 * P.eta) := by omega
    have h2 : 6 * P.eta + 12 * g.val + p.val < 6 * P.eta + 12 * P.t := by omega
    rw [dite_eq_right h1, dite_eq_left h2]
    congr 1 <;> (apply Fin.ext; dsimp; omega)
  | dia g p =>
    unfold toChain fromChain
    have h1 : ¬ (6 * P.eta + 12 * P.t + 8 * g.val + p.val < 6 * P.eta) := by omega
    have h2 : ¬ (6 * P.eta + 12 * P.t + 8 * g.val + p.val < 6 * P.eta + 12 * P.t) := by omega
    rw [dite_eq_right h1, dite_eq_right h2]
    congr 1 <;> (apply Fin.ext; dsimp; omega)

theorem toChain_injective (P : Params) : Function.Injective (toChain P) := by
  intro w₁ w₂ h
  have := congrArg (fromChain P) h
  simpa [fromChain_toChain] using this

theorem fromChain_injective (P : Params) : Function.Injective (fromChain P) := by
  intro m₁ m₂ h
  have := congrArg (toChain P) h
  simpa [toChain_fromChain] using this

/-- Internal matching partner within each gadget (from Theorem 11 of `Paper.typ`). -/
def sixMatch (e : ℕ) (p : Fin 6) : Fin 6 :=
  if e = 0 then
    match p with
    | 0 => 3 | 3 => 0 | 1 => 4 | 4 => 1 | 2 => 5 | 5 => 2
  else
    match p with
    | 0 => 2 | 2 => 0 | 1 => 4 | 4 => 1 | 3 => 5 | 5 => 3

def triMatch (p : Fin 12) : Fin 12 :=
  match p with
  | 0 => 2 | 2 => 0 | 3 => 5 | 5 => 3 | 6 => 8 | 8 => 6 | 9 => 11 | 11 => 9
  | 1 => 4 | 4 => 1 | 7 => 10 | 10 => 7

def diaMatch (p : Fin 8) : Fin 8 :=
  match p with
  | 0 => 2 | 2 => 0 | 1 => 3 | 3 => 1 | 4 => 6 | 6 => 4 | 5 => 7 | 7 => 5

def matchPartner (P : Params) : Internal P → Internal P
  | .six k p => .six k (sixMatch P.e p)
  | .tri g p => .tri g (triMatch p)
  | .dia g p => .dia g (diaMatch p)

theorem matchPartner_involutive (P : Params) (w : Internal P) :
    matchPartner P (matchPartner P w) = w := by
  cases w with
  | six k p =>
    simp only [matchPartner]; congr 1
    by_cases he : P.e = 0 <;> fin_cases p <;> simp [sixMatch, he]
  | tri g p =>
    simp only [matchPartner]; congr 1
    fin_cases p <;> rfl
  | dia g p =>
    simp only [matchPartner]; congr 1
    fin_cases p <;> rfl

theorem matchPartner_dist (P : Params) (w : Internal P) :
    let a := (toChain P w).val
    let b := (toChain P (matchPartner P w)).val
    a ≠ b ∧ a + 1 ≠ b ∧ b + 1 ≠ a := by
  cases w with
  | six k p =>
    simp only [matchPartner, toChain]
    by_cases he : P.e = 0 <;> fin_cases p <;> simp [sixMatch, he] <;> omega
  | tri g p =>
    simp only [matchPartner, toChain]
    fin_cases p <;> simp [triMatch] <;> omega
  | dia g p =>
    simp only [matchPartner, toChain]
    fin_cases p <;> simp [diaMatch] <;> omega

/-! ### 4-colouring (0 = A, 1 = B, 2 = C, 3 = D) -/

def sixColor : Fin 6 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 3

def internalColor (P : Params) : Internal P → Fin 4
  | .six _ p => sixColor p
  | .tri _ p => ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩
  | .dia _ p => ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩

def color (P : Params) : Vertex P → Fin 4
  | .rung i s =>
    if i.val % 2 = 0 then (if s then 1 else 0) else (if s then 3 else 2)
  | .int w => internalColor P w

theorem fromChain_zero_color (P : Params) (hpos : 0 < P.chainLen) :
    internalColor P (fromChain P ⟨0, hpos⟩) = 0 := by
  unfold fromChain
  split_ifs with h1 h2
  · rfl
  · simp [internalColor]
  · simp [internalColor]

theorem fromChain_last_color (P : Params) (hpos : 0 < P.chainLen) :
    internalColor P (fromChain P ⟨P.chainLen - 1, by omega⟩) = 3 := by
  unfold fromChain
  split_ifs with h1 h2
  · dsimp only at h1
    have hth : P.t = 0 ∧ P.h = 0 := by unfold Params.chainLen at *; omega
    have hmod : (P.chainLen - 1) % 6 = 5 := by unfold Params.chainLen at *; omega
    simp [internalColor, sixColor, hmod]
  · dsimp only at h1 h2
    have hh : P.h = 0 := by unfold Params.chainLen at *; omega
    have hmod : (P.chainLen - 1 - 6 * P.eta) % 12 = 11 := by unfold Params.chainLen at *; omega
    simp [internalColor, hmod]
  · dsimp only at h1 h2
    have hmod : (P.chainLen - 1 - (6 * P.eta + 12 * P.t)) % 8 = 7 := by
      unfold Params.chainLen at *; omega
    simp [internalColor, hmod]

private theorem sixColor_step_ne (p q : Fin 6) (h : q.val = (p.val + 1) % 6) :
    sixColor p ≠ sixColor q := by
  fin_cases p <;> fin_cases q <;> simp_all [sixColor]

theorem chain_step_color_ne (P : Params) (k : ℕ) (hk : k + 1 < P.chainLen) :
    internalColor P (fromChain P ⟨k, by omega⟩) ≠
    internalColor P (fromChain P ⟨k + 1, hk⟩) := by
  simp only [fromChain]
  split_ifs
  · exact sixColor_step_ne _ _ (by dsimp; omega)
  · have hA : k % 6 = 5 := by omega
    have hB : (k + 1 - 6 * P.eta) % 12 = 0 := by omega
    simp [internalColor, sixColor, hA, hB]
  · have hA : k % 6 = 5 := by omega
    have hB : (k + 1 - (6 * P.eta + 12 * P.t)) % 8 = 0 := by omega
    simp [internalColor, sixColor, hA, hB]
  · omega
  · simp only [internalColor, ne_eq, Fin.mk.injEq]
    omega
  · have hA : (k - 6 * P.eta) % 12 = 11 := by omega
    have hB : (k + 1 - (6 * P.eta + 12 * P.t)) % 8 = 0 := by omega
    simp [internalColor, hA, hB]
  · omega
  · omega
  · simp only [internalColor, ne_eq, Fin.mk.injEq]
    omega

theorem matchPartner_color_ne (P : Params) (w : Internal P) :
    internalColor P w ≠ internalColor P (matchPartner P w) := by
  cases w with
  | six k p =>
    by_cases he : P.e = 0 <;> fin_cases p <;> simp [matchPartner, internalColor, sixMatch, sixColor, he]
  | tri g p =>
    fin_cases p <;> simp [matchPartner, internalColor, triMatch]
  | dia g p =>
    fin_cases p <;> simp [matchPartner, internalColor, diaMatch]

/-! ### Graph definition (`twistedLadder`) -/

/-- Ladder edges between rung `i` and rung `nextRung P i` controlled by bit `x i`. -/
def ladderAdj (P : Params) (x : Cube P.b) (u v : Vertex P) : Prop :=
  ∃ (i : Fin P.b) (s : Bool),
    (u = .rung i s ∧ v = .rung (nextRung P i) (xor s (x i))) ∨
    (v = .rung i s ∧ u = .rung (nextRung P i) (xor s (x i)))

/-- Rung edges on all rungs `i ≠ 0` (and also on rung `0` when `chainLen = 0`). -/
def rungAdj (P : Params) (u v : Vertex P) : Prop :=
  ∃ (i : Fin P.b) (s : Bool),
    (i.val ≠ 0 ∨ P.chainLen = 0) ∧ u = .rung i s ∧ v = .rung i (!s)

/-- Path edges replacing the B–A edge of rung `0` when `chainLen > 0`. -/
def pathAdj (P : Params) (u v : Vertex P) : Prop :=
  (∃ hpos : 0 < P.chainLen,
    (u = .rung ⟨0, P.b_pos⟩ true ∧ v = .int (fromChain P ⟨0, hpos⟩)) ∨
    (v = .rung ⟨0, P.b_pos⟩ true ∧ u = .int (fromChain P ⟨0, hpos⟩)) ∨
    (u = .int (fromChain P ⟨P.chainLen - 1, by omega⟩) ∧ v = .rung ⟨0, P.b_pos⟩ false) ∨
    (v = .int (fromChain P ⟨P.chainLen - 1, by omega⟩) ∧ u = .rung ⟨0, P.b_pos⟩ false)) ∨
  (∃ (k : ℕ) (hk : k + 1 < P.chainLen),
    (u = .int (fromChain P ⟨k, by omega⟩) ∧ v = .int (fromChain P ⟨k + 1, hk⟩)) ∨
    (v = .int (fromChain P ⟨k, by omega⟩) ∧ u = .int (fromChain P ⟨k + 1, hk⟩)))

/-- Internal matching edges inside the `six`, `tri`, and `dia` gadgets. -/
def matchAdj (P : Params) (u v : Vertex P) : Prop :=
  ∃ w : Internal P, u = .int w ∧ v = .int (matchPartner P w)

/-- All edges independent of the switch bits `x`. -/
def fixedAdj (P : Params) (u v : Vertex P) : Prop :=
  rungAdj P u v ∨ pathAdj P u v ∨ matchAdj P u v

/-- Adjacency relation of the twisted-ladder graph `G_x`. -/
def twistedLadder (P : Params) (x : Cube P.b) (u v : Vertex P) : Prop :=
  ladderAdj P x u v ∨ fixedAdj P u v

theorem twistedLadder_symm (P : Params) (x : Cube P.b) {u v : Vertex P}
    (h : twistedLadder P x u v) : twistedLadder P x v u := by
  rcases h with ⟨i, s, h1 | h2⟩ | ⟨i, s, hi, rfl, rfl⟩ | hpath | ⟨w, rfl, rfl⟩
  · exact Or.inl ⟨i, s, Or.inr h1⟩
  · exact Or.inl ⟨i, s, Or.inl h2⟩
  · exact Or.inr (Or.inl ⟨i, !s, hi, rfl, by simp⟩)
  · rcases hpath with ⟨hpos, h1 | h2 | h3 | h4⟩ | ⟨k, hk, h1 | h2⟩
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inr (Or.inl h1)⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inl h2⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inr (Or.inr (Or.inr h3))⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inr (Or.inr (Or.inl h4))⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨k, hk, Or.inr h1⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨k, hk, Or.inl h2⟩)))
  · exact Or.inr (Or.inr (Or.inr ⟨matchPartner P w, rfl, by rw [matchPartner_involutive]⟩))

theorem twistedLadder_color_ne (P : Params) (x : Cube P.b) {u v : Vertex P}
    (h : twistedLadder P x u v) : color P u ≠ color P v := by
  have hparity : ∀ i : Fin P.b, (nextRung P i).val % 2 ≠ i.val % 2 := by
    intro i
    simp only [nextRung]
    have hi := i.isLt; have he := P.b_even
    by_cases hlast : i.val + 1 = P.b
    · have h1 : (i.val + 1) % P.b = 0 := by rw [hlast, Nat.mod_self]
      rw [h1]; omega
    · have h1 : (i.val + 1) % P.b = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]; omega
  rcases h with ⟨i, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, s, _, rfl, rfl⟩ | hpath | ⟨w, rfl, rfl⟩
  · have hp := hparity i
    by_cases h0 : i.val % 2 = 0
    · have h1 : (nextRung P i).val % 2 ≠ 0 := by omega
      simp only [color, h0, h1, ↓reduceIte]
      cases s <;> cases x i <;> decide
    · have h1 : (nextRung P i).val % 2 = 0 := by omega
      simp only [color, h0, h1, ↓reduceIte]
      cases s <;> cases x i <;> decide
  · have hp := hparity i
    by_cases h0 : i.val % 2 = 0
    · have h1 : (nextRung P i).val % 2 ≠ 0 := by omega
      simp only [color, h0, h1, ↓reduceIte]
      cases s <;> cases x i <;> decide
    · have h1 : (nextRung P i).val % 2 = 0 := by omega
      simp only [color, h0, h1, ↓reduceIte]
      cases s <;> cases x i <;> decide
  · by_cases h0 : i.val % 2 = 0 <;> simp only [color, h0, ↓reduceIte] <;> cases s <;> decide
  · rcases hpath with ⟨hpos, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp [color, fromChain_zero_color P hpos]
    · simp [color, fromChain_zero_color P hpos]
    · simp [color, fromChain_last_color P hpos]
    · simp [color, fromChain_last_color P hpos]
    · exact chain_step_color_ne P k hk
    · exact (chain_step_color_ne P k hk).symm
  · exact matchPartner_color_ne P w

theorem twistedLadder_irrefl (P : Params) (x : Cube P.b) (u : Vertex P) :
    ¬ twistedLadder P x u u :=
  fun h => twistedLadder_color_ne P x h rfl

/-! ### Exact 3-regularity (cubicity) -/

/-- Explicit three neighbors of every vertex in `twistedLadder P x`. -/
def nbr1 (P : Params) (x : Cube P.b) : Vertex P → Vertex P
  | .rung i s => .rung (nextRung P i) (xor s (x i))
  | .int w =>
    let k := (toChain P w).val
    if hk : k = 0 then .rung ⟨0, P.b_pos⟩ true
    else .int (fromChain P ⟨k - 1, by have := (toChain P w).isLt; omega⟩)

def nbr2 (P : Params) (x : Cube P.b) : Vertex P → Vertex P
  | .rung i s => .rung (prevRung P i) (xor s (x (prevRung P i)))
  | .int w =>
    let k := (toChain P w).val
    if hk : k + 1 < P.chainLen then .int (fromChain P ⟨k + 1, hk⟩)
    else .rung ⟨0, P.b_pos⟩ false

def nbr3 (P : Params) : Vertex P → Vertex P
  | .rung i s =>
    if h : i.val = 0 ∧ 0 < P.chainLen then
      if s then .int (fromChain P ⟨0, h.2⟩)
      else .int (fromChain P ⟨P.chainLen - 1, by omega⟩)
    else .rung i (!s)
  | .int w => .int (matchPartner P w)

private theorem twistedLadder_iff_nbr (P : Params) (x : Cube P.b) (u v : Vertex P) :
    twistedLadder P x u v ↔ v = nbr1 P x u ∨ v = nbr2 P x u ∨ v = nbr3 P u := by
  cases u with
  | rung i s =>
    constructor
    · intro h
      rcases h with ⟨j, s', ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ | ⟨j, s', hj, hu, hv⟩ | hpath | ⟨w, hu, _⟩
      · cases hu; left; exact hv
      · injection hu with h1 h2
        subst h2
        have hji : j = prevRung P i :=
          (by simpa [prevRung_nextRung] using congrArg (prevRung P) h1 : prevRung P i = j).symm
        subst hji
        right; left
        have hs : s' = xor (xor s' (x (prevRung P i))) (x (prevRung P i)) := by
          cases s' <;> cases x (prevRung P i) <;> rfl
        simp only [nbr2, hv]
        exact congrArg (Vertex.rung (prevRung P i)) hs
      · cases hu
        right; right
        simp only [nbr3, hv]
        have hnot : ¬ (i.val = 0 ∧ 0 < P.chainLen) := by omega
        simp [hnot]
      · rcases hpath with ⟨hpos, ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ |
            ⟨k, hk, ⟨hu, _⟩ | ⟨_, hu⟩⟩
        · cases hu; right; right; simp [nbr3, hpos, hv]
        · cases hu
        · cases hu
        · cases hu; right; right; simp [nbr3, hpos, hv]
        · cases hu
        · cases hu
      · cases hu
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨i, s, Or.inl ⟨rfl, rfl⟩⟩
      · refine Or.inl ⟨prevRung P i, xor s (x (prevRung P i)), Or.inr ⟨rfl, ?_⟩⟩
        simp only [nextRung_prevRung]
        have hs : xor (xor s (x (prevRung P i))) (x (prevRung P i)) = s := by
          cases s <;> cases x (prevRung P i) <;> rfl
        rw [hs]
      · simp only [nbr3]
        split_ifs with h hs
        · subst hs
          have hi0 : i = ⟨0, P.b_pos⟩ := Fin.ext h.1
          subst hi0
          exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2, Or.inl ⟨rfl, rfl⟩⟩)))
        · have hs' : s = false := by cases s <;> simp_all
          subst hs'
          have hi0 : i = ⟨0, P.b_pos⟩ := Fin.ext h.1
          subst hi0
          exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)))
        · refine Or.inr (Or.inl ⟨i, s, ?_, rfl, rfl⟩)
          omega
  | int w =>
    constructor
    · intro h
      rcases h with ⟨j, s', ⟨hu, _⟩ | ⟨_, hu⟩⟩ | ⟨j, s', _, hu, _⟩ | hpath | ⟨w', hu, hv⟩
      · cases hu
      · cases hu
      · cases hu
      · rcases hpath with ⟨hpos, ⟨hu, _⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨_, hu⟩⟩ |
            ⟨k, hk, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
        · cases hu
        · cases hu
          left
          simp only [nbr1, toChain_fromChain, ↓reduceDIte, hv]
        · cases hu
          right; left
          have hnot : ¬ (P.chainLen - 1 + 1 < P.chainLen) := by omega
          simp only [nbr2, toChain_fromChain, hnot, ↓reduceDIte, hv]
        · cases hu
        · cases hu
          right; left
          simp only [nbr2, toChain_fromChain, hk, ↓reduceDIte, hv]
        · cases hu
          left
          have hne : k + 1 ≠ 0 := by omega
          simp only [nbr1, toChain_fromChain, hne, ↓reduceDIte, hv]
          congr 2
      · cases hu; right; right; exact hv
    · rintro (rfl | rfl | rfl)
      · simp only [nbr1]
        split_ifs with hk
        · have hpos : 0 < P.chainLen := Nat.lt_of_le_of_lt (Nat.zero_le _) (toChain P w).isLt
          have hw : w = fromChain P ⟨0, hpos⟩ :=
            (fromChain_toChain P w).symm.trans (congrArg (fromChain P) (Fin.ext hk))
          exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inr (Or.inl ⟨rfl, by rw [hw]⟩)⟩)))
        · have hlt : (toChain P w).val - 1 + 1 < P.chainLen := by
            have := (toChain P w).isLt; omega
          have hw : w = fromChain P ⟨(toChain P w).val - 1 + 1, hlt⟩ :=
            (fromChain_toChain P w).symm.trans (congrArg (fromChain P) (Fin.ext (by dsimp; omega)))
          exact Or.inr (Or.inr (Or.inl (Or.inr ⟨(toChain P w).val - 1, hlt, Or.inr ⟨rfl, congrArg Vertex.int hw⟩⟩)))
      · simp only [nbr2]
        split_ifs with hk
        · have hw : w = fromChain P ⟨(toChain P w).val, by omega⟩ :=
            (fromChain_toChain P w).symm.trans (congrArg (fromChain P) (Fin.ext rfl))
          exact Or.inr (Or.inr (Or.inl (Or.inr ⟨(toChain P w).val, hk, Or.inl ⟨congrArg Vertex.int hw, rfl⟩⟩)))
        · have hpos : 0 < P.chainLen := Nat.lt_of_le_of_lt (Nat.zero_le _) (toChain P w).isLt
          have hlast : (toChain P w).val = P.chainLen - 1 := by
            have := (toChain P w).isLt; omega
          have hw : w = fromChain P ⟨P.chainLen - 1, by omega⟩ :=
            (fromChain_toChain P w).symm.trans (congrArg (fromChain P) (Fin.ext hlast))
          exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inr (Or.inr (Or.inl ⟨by rw [hw], rfl⟩))⟩)))
      · exact Or.inr (Or.inr (Or.inr ⟨w, rfl, rfl⟩))

private theorem nbr_distinct (P : Params) (x : Cube P.b) (u : Vertex P) :
    nbr1 P x u ≠ nbr2 P x u ∧ nbr1 P x u ≠ nbr3 P u ∧ nbr2 P x u ≠ nbr3 P u := by
  cases u with
  | rung i s =>
    refine ⟨?_, ?_, ?_⟩
    · intro h; injection h with hi; exact nextRung_ne_prevRung P i hi
    · simp only [nbr1, nbr3]
      split_ifs
      · intro h; cases h
      · intro h; cases h
      · intro h; injection h with hi; exact nextRung_ne_self P i hi
    · simp only [nbr2, nbr3]
      split_ifs
      · intro h; cases h
      · intro h; cases h
      · intro h; injection h with hi; exact prevRung_ne_self P i hi
  | int w =>
    have hdist := matchPartner_dist P w
    have hpos : 0 < P.chainLen := Nat.lt_of_le_of_lt (Nat.zero_le _) (toChain P w).isLt
    have hge6 : 6 ≤ P.chainLen := P.chainLen_ge_six hpos
    refine ⟨?_, ?_, ?_⟩
    · simp only [nbr1, nbr2]
      split_ifs with h1 h2 h2
      · intro h; cases h
      · intro h; cases h
      · intro h
        injection h with hw
        have := congrArg (fun z => (toChain P z).val) hw
        simp only [toChain_fromChain] at this
        omega
      · intro h; cases h
    · simp only [nbr1, nbr3]
      split_ifs with h1
      · intro h; cases h
      · intro h
        injection h with hw
        have := congrArg (fun z => (toChain P z).val) hw
        simp only [toChain_fromChain] at this
        omega
    · simp only [nbr2, nbr3]
      split_ifs with h2
      · intro h
        injection h with hw
        have := congrArg (fun z => (toChain P z).val) hw
        simp only [toChain_fromChain] at this
        omega
      · intro h; cases h

/-- Degree of a vertex in `twistedLadder P x`. -/
def degree (P : Params) (x : Cube P.b) (u : Vertex P) : ℕ :=
  (univ.filter fun v => twistedLadder P x u v).card

/-- `twistedLadder P x` is simple (irreflexive, symmetric) and 3-regular (cubic). -/
theorem twistedLadder_simple_cubic (P : Params) (x : Cube P.b) :
    (∀ u, ¬ twistedLadder P x u u) ∧
    (∀ u v, twistedLadder P x u v → twistedLadder P x v u) ∧
    (∀ u, degree P x u = 3) := by
  refine ⟨twistedLadder_irrefl P x, fun _ _ h => twistedLadder_symm P x h, fun u => ?_⟩
  unfold degree
  have hset : (univ.filter fun v => twistedLadder P x u v) =
      {nbr1 P x u, nbr2 P x u, nbr3 P u} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact twistedLadder_iff_nbr P x u v
  rw [hset]
  obtain ⟨h12, h13, h23⟩ := nbr_distinct P x u
  rw [card_insert_of_notMem (by simp [h12, h13]),
      card_insert_of_notMem (by simp [h23]), card_singleton]

/-! ### Proper 4-colouring and exact colour-class counts -/

/-- Expected colour-class cardinality for colour `c : Fin 4` (`A, B, C, D`):
    `r + eta` for A and D, and `r + 2 * eta` for B and C. -/
def colorCount (P : Params) (c : Fin 4) : ℕ :=
  match c with
  | 0 => P.r + P.eta
  | 1 => P.r + 2 * P.eta
  | 2 => P.r + 2 * P.eta
  | 3 => P.r + P.eta

/-- `color P` is a proper 4-colouring of `twistedLadder P x` with exact colour-class counts
    matching Theorem 11/12 (`r` vertices per colour plus `A, B, C, B, C, D` if `eta = 1`). -/
theorem twistedLadder_proper_coloring (P : Params) (x : Cube P.b) :
    (∀ u v, twistedLadder P x u v → color P u ≠ color P v) ∧
    (∀ c : Fin 4, (univ.filter fun v : Vertex P => color P v = c).card = colorCount P c) := by
  refine ⟨fun _ _ h => twistedLadder_color_ne P x h, fun c => ?_⟩
  -- Split `Vertex P` into `rung`, `six`, `tri`, `dia` via `vertexEquiv` and `internalEquiv`.
  have hcard : (univ.filter fun v : Vertex P => color P v = c).card =
      ∑ v : Vertex P, if color P v = c then 1 else 0 := by
    rw [card_filter]
  rw [hcard]
  have hsum : (∑ v : Vertex P, if color P v = c then 1 else 0) =
      (∑ p : Fin P.b × Bool, if color P (.rung p.1 p.2) = c then 1 else 0) +
      (∑ p : Fin P.eta × Fin 6, if sixColor p.2 = c then 1 else 0) +
      (∑ p : Fin P.t × Fin 12, if (⟨p.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0) +
      (∑ p : Fin P.h × Fin 8, if (⟨p.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0) := by
    rw [Fintype.sum_equiv (vertexEquiv P) _
      (fun z => match z with
        | .inl p => if color P (.rung p.1 p.2) = c then 1 else 0
        | .inr w => if internalColor P w = c then 1 else 0)
      (by rintro (⟨i, s⟩ | w) <;> rfl)]
    rw [Fintype.sum_sum_type]
    dsimp only
    have hint : (∑ w : Internal P, if internalColor P w = c then 1 else 0) =
        ∑ z : (Fin P.eta × Fin 6) ⊕ (Fin P.t × Fin 12) ⊕ (Fin P.h × Fin 8),
          match z with
          | .inl p => if sixColor p.2 = c then 1 else 0
          | .inr (.inl p) => if (⟨p.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0
          | .inr (.inr p) => if (⟨p.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0 :=
      Fintype.sum_equiv (internalEquiv P) _ _ (by rintro (⟨k, p⟩ | ⟨g, p⟩ | ⟨g, p⟩) <;> rfl)
    rw [hint]
    simp only [Fintype.sum_sum_type]
    omega
  rw [hsum]
  -- Evaluate each of the 4 sums
  have hrung : (∑ p : Fin P.b × Bool, if color P (.rung p.1 p.2) = c then 1 else 0) = P.R := by
    rw [Fintype.sum_prod_type]
    let hbij : Fin P.b ≃ Fin P.R × Fin 2 :=
      { toFun := fun i => (⟨i.val / 2, by have := i.isLt; unfold Params.b at this; omega⟩,
                           ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
        invFun := fun q => ⟨2 * q.1.val + q.2.val, by unfold Params.b; omega⟩
        left_inv := fun i => by apply Fin.ext; dsimp; omega
        right_inv := fun q => by
          apply Prod.ext <;> (apply Fin.ext; dsimp; omega) }
    rw [Fintype.sum_equiv hbij _
      (fun q => ∑ s : Bool, if (if q.2.val = 0 then (if s then (1 : Fin 4) else 0)
                                else (if s then 3 else 2)) = c then 1 else 0)
      (by
        intro i
        apply sum_congr rfl; intro s _
        rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ q : Fin P.R,
        (∑ j : Fin 2, ∑ s : Bool,
          if (if j.val = 0 then (if s then (1 : Fin 4) else 0)
              else (if s then 3 else 2)) = c then 1 else 0) = 1 := by
      intro _; fin_cases c <;> decide
    rw [sum_congr rfl fun q _ => hinner q]
    simp
  have hsix : (∑ p : Fin P.eta × Fin 6, if sixColor p.2 = c then 1 else 0) =
      P.eta * (match c with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1) := by
    rw [Fintype.sum_prod_type]
    have hinner : (∑ p : Fin 6, if sixColor p = c then 1 else 0) =
        (match c with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1) := by
      fin_cases c <;> decide
    simp [hinner]
  have htri : (∑ p : Fin P.t × Fin 12,
      if (⟨p.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0) = 3 * P.t := by
    rw [Fintype.sum_prod_type]
    have hinner : (∑ p : Fin 12,
        if (⟨p.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0) = 3 := by
      fin_cases c <;> decide
    simp [hinner, Nat.mul_comm]
  have hdia : (∑ p : Fin P.h × Fin 8,
      if (⟨p.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0) = 2 * P.h := by
    rw [Fintype.sum_prod_type]
    have hinner : (∑ p : Fin 8,
        if (⟨p.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c then 1 else 0) = 2 := by
      fin_cases c <;> decide
    simp [hinner, Nat.mul_comm]
  rw [hrung, hsix, htri, hdia]
  have hr := P.three_t_add_two_h_add_R
  fin_cases c <;> simp [colorCount] <;> omega

/-! ### Connectivity -/

abbrev Reach (P : Params) (x : Cube P.b) :=
  Relation.ReflTransGen (twistedLadder P x)

private theorem reach_symm (P : Params) (x : Cube P.b) {u v : Vertex P}
    (h : Reach P x u v) : Reach P x v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .head (twistedLadder_symm P x he) ih

private theorem reach_chain_to_rung0 (P : Params) (x : Cube P.b) (m : Fin P.chainLen) :
    Reach P x (.int (fromChain P m)) (.rung ⟨0, P.b_pos⟩ false) := by
  suffices ∀ d (k : ℕ) (hk : k < P.chainLen), P.chainLen - 1 - k = d →
      Reach P x (.int (fromChain P ⟨k, hk⟩)) (.rung ⟨0, P.b_pos⟩ false) by
    exact this (P.chainLen - 1 - m.val) m.val m.isLt rfl
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hpos : 0 < P.chainLen := by omega
    have hlast : k = P.chainLen - 1 := by omega
    subst hlast
    exact .single (Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))))
  | succ d ih =>
    intro k hk hd
    have hk1 : k + 1 < P.chainLen := by omega
    have hstep : twistedLadder P x (.int (fromChain P ⟨k, hk⟩)) (.int (fromChain P ⟨k + 1, hk1⟩)) :=
      Or.inr (Or.inr (Or.inl (Or.inr ⟨k, hk1, Or.inl ⟨rfl, rfl⟩⟩)))
    exact .head hstep (ih (k + 1) hk1 (by omega))

private theorem reach_rung0_true_false (P : Params) (x : Cube P.b) :
    Reach P x (.rung ⟨0, P.b_pos⟩ true) (.rung ⟨0, P.b_pos⟩ false) := by
  by_cases h0 : P.chainLen = 0
  · exact .single (Or.inr (Or.inl ⟨⟨0, P.b_pos⟩, true, Or.inr h0, rfl, rfl⟩))
  · have hpos : 0 < P.chainLen := Nat.pos_of_ne_zero h0
    have hstep : twistedLadder P x (.rung ⟨0, P.b_pos⟩ true) (.int (fromChain P ⟨0, hpos⟩)) :=
      Or.inr (Or.inr (Or.inl (Or.inl ⟨hpos, Or.inl ⟨rfl, rfl⟩⟩)))
    exact .head hstep (reach_chain_to_rung0 P x ⟨0, hpos⟩)

private theorem reach_rung_to_rung0 (P : Params) (x : Cube P.b) (i : Fin P.b) (s : Bool) :
    Reach P x (.rung i s) (.rung ⟨0, P.b_pos⟩ false) := by
  suffices ∀ k (hk : k < P.b) (s : Bool), Reach P x (.rung ⟨k, hk⟩ s) (.rung ⟨0, P.b_pos⟩ false) by
    exact this i.val i.isLt s
  intro k
  induction k with
  | zero =>
    intro _ s
    cases s
    · exact .refl
    · exact reach_rung0_true_false P x
  | succ k ih =>
    intro hk s
    have hk0 : k < P.b := by omega
    let prev : Fin P.b := ⟨k, hk0⟩
    have hnext : nextRung P prev = ⟨k + 1, hk⟩ := by
      apply Fin.ext; simp [nextRung, prev, Nat.mod_eq_of_lt hk]
    have hstep : twistedLadder P x (.rung ⟨k + 1, hk⟩ s) (.rung prev (xor s (x prev))) := by
      refine Or.inl ⟨prev, xor s (x prev), Or.inr ⟨rfl, ?_⟩⟩
      rw [hnext]
      have hs : xor (xor s (x prev)) (x prev) = s := by cases s <;> cases x prev <;> rfl
      rw [hs]
    exact .head hstep (ih hk0 (xor s (x prev)))

/-- `twistedLadder P x` is connected. -/
theorem twistedLadder_connected (P : Params) (x : Cube P.b) :
    ∀ u v : Vertex P, Reach P x u v := by
  have toZero : ∀ u : Vertex P, Reach P x u (.rung ⟨0, P.b_pos⟩ false) := by
    rintro (⟨i, s⟩ | w)
    · exact reach_rung_to_rung0 P x i s
    · rw [← fromChain_toChain P w]
      exact reach_chain_to_rung0 P x (toChain P w)
  intro u v
  exact (toZero u).trans (reach_symm P x (toZero v))

/-! ### Exact independence number and minimum vertex cover -/

def IsIndepSet (P : Params) (x : Cube P.b) (I : Finset (Vertex P)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ twistedLadder P x u v

def IsVertexCover (P : Params) (x : Cube P.b) (C : Finset (Vertex P)) : Prop :=
  ∀ u v, twistedLadder P x u v → u ∈ C ∨ v ∈ C

private theorem path_adj_of_chain_succ (P : Params) (x : Cube P.b) (w₁ w₂ : Internal P)
    (h : (toChain P w₁).val + 1 = (toChain P w₂).val) :
    twistedLadder P x (.int w₁) (.int w₂) := by
  have hk : (toChain P w₁).val + 1 < P.chainLen := by rw [h]; exact (toChain P w₂).isLt
  have hw₁ : w₁ = fromChain P ⟨(toChain P w₁).val, (toChain P w₁).isLt⟩ :=
    (fromChain_toChain P w₁).symm
  have hw₂ : w₂ = fromChain P ⟨(toChain P w₁).val + 1, hk⟩ := by
    rw [← fromChain_toChain P w₂]; congr 1; exact Fin.ext h.symm
  exact Or.inr (Or.inr (Or.inl (Or.inr ⟨(toChain P w₁).val, hk, Or.inl ⟨by rw [← hw₁], by rw [← hw₂]⟩⟩)))

private theorem indep_edge_card {α : Type} [DecidableEq α] (I : Finset α) {a b : α}
    (h : ¬ (a ∈ I ∧ b ∈ I)) : (I ∩ {a, b}).card ≤ 1 := by
  by_cases ha : a ∈ I
  · have hb : b ∉ I := fun hb => h ⟨ha, hb⟩
    have hsub : I ∩ {a, b} ⊆ {a} := by
      intro z hz
      simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz.2 with rfl | rfl
      · rfl
      · exact absurd hz.1 hb
    exact (card_le_card hsub).trans (by simp)
  · have hsub : I ∩ {a, b} ⊆ {b} := by
      intro z hz
      simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz.2 with rfl | rfl
      · exact absurd hz.1 ha
      · rfl
    exact (card_le_card hsub).trans (by simp)

private theorem indep_tri_card {α : Type} [DecidableEq α] (I : Finset α) {a b c : α}
    (hab : ¬ (a ∈ I ∧ b ∈ I)) (hac : ¬ (a ∈ I ∧ c ∈ I)) (hbc : ¬ (b ∈ I ∧ c ∈ I)) :
    (I ∩ {a, b, c}).card ≤ 1 := by
  by_cases ha : a ∈ I
  · have hb : b ∉ I := fun hb => hab ⟨ha, hb⟩
    have hc : c ∉ I := fun hc => hac ⟨ha, hc⟩
    have hsub : I ∩ {a, b, c} ⊆ {a} := by
      intro z hz
      simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz.2 with rfl | rfl | rfl
      · rfl
      · exact absurd hz.1 hb
      · exact absurd hz.1 hc
    exact (card_le_card hsub).trans (by simp)
  · have hsub : I ∩ {a, b, c} ⊆ I ∩ {b, c} := by
      intro z hz
      simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz.2 with rfl | rfl | rfl
      · exact absurd hz.1 ha
      · exact ⟨hz.1, Or.inl rfl⟩
      · exact ⟨hz.1, Or.inr rfl⟩
    exact (card_le_card hsub).trans (indep_edge_card I hbc)

private theorem indep_six_le (P : Params) (x : Cube P.b) {I : Finset (Vertex P)}
    (hI : IsIndepSet P x I) (k : Fin P.eta) :
    (univ.filter fun p : Fin 6 => Vertex.int (.six k p) ∈ I).card ≤ 3 - P.e := by
  let S : Finset (Fin 6) := univ.filter fun p => Vertex.int (.six k p) ∈ I
  have hadj_step : ∀ p q : Fin 6, p.val + 1 = q.val → ¬ (p ∈ S ∧ q ∈ S) := by
    intro p q hpq ⟨hp, hq⟩
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hq).2
    exact hI _ h1 _ h2 (path_adj_of_chain_succ P x (.six k p) (.six k q) (by simp [toChain]; omega))
  have hadj_match : ∀ p : Fin 6, ¬ (p ∈ S ∧ sixMatch P.e p ∈ S) := by
    intro p ⟨hp, hq⟩
    exact hI _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2
      (Or.inr (Or.inr (Or.inr ⟨.six k p, rfl, rfl⟩)))
  by_cases he : P.e = 0
  · rw [he]
    have huniv : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5}) := by
      ext p; simp only [mem_union, mem_inter, mem_insert, mem_singleton]
      fin_cases p <;> tauto
    have h1 := indep_edge_card S (hadj_step 0 1 rfl)
    have h2 := indep_edge_card S (hadj_step 2 3 rfl)
    have h3 := indep_edge_card S (hadj_step 4 5 rfl)
    calc S.card
        = ((S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5})).card := by rw [← huniv]
      _ ≤ ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})).card + (S ∩ {4, 5}).card := card_union_le _ _
      _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 3 - 0 := by omega
  · have he1 : P.e = 1 := by have := P.e_le_one; omega
    rw [he1]
    have huniv : S = (S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5}) := by
      ext p; simp only [mem_union, mem_inter, mem_insert, mem_singleton]
      fin_cases p <;> tauto
    have hm02 : ¬ ((0 : Fin 6) ∈ S ∧ (2 : Fin 6) ∈ S) := by
      simpa [sixMatch, he1] using hadj_match 0
    have hm35 : ¬ ((3 : Fin 6) ∈ S ∧ (5 : Fin 6) ∈ S) := by
      simpa [sixMatch, he1] using hadj_match 3
    have h1 := indep_tri_card S (hadj_step 0 1 rfl) hm02 (hadj_step 1 2 rfl)
    have h2 := indep_tri_card S (hadj_step 3 4 rfl) hm35 (hadj_step 4 5 rfl)
    calc S.card
        = ((S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5})).card := by rw [← huniv]
      _ ≤ (S ∩ {0, 1, 2}).card + (S ∩ {3, 4, 5}).card := card_union_le _ _
      _ ≤ 3 - 1 := by omega

private theorem indep_tri_le (P : Params) (x : Cube P.b) {I : Finset (Vertex P)}
    (hI : IsIndepSet P x I) (g : Fin P.t) :
    (univ.filter fun p : Fin 12 => Vertex.int (.tri g p) ∈ I).card ≤ 4 := by
  let S : Finset (Fin 12) := univ.filter fun p => Vertex.int (.tri g p) ∈ I
  have hadj_step : ∀ p q : Fin 12, p.val + 1 = q.val → ¬ (p ∈ S ∧ q ∈ S) := by
    intro p q hpq ⟨hp, hq⟩
    exact hI _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2
      (path_adj_of_chain_succ P x (.tri g p) (.tri g q) (by simp [toChain]; omega))
  have hadj_match : ∀ p : Fin 12, ¬ (p ∈ S ∧ triMatch p ∈ S) := by
    intro p ⟨hp, hq⟩
    exact hI _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2
      (Or.inr (Or.inr (Or.inr ⟨.tri g p, rfl, rfl⟩)))
  have huniv : S = (S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5}) ∪ (S ∩ {6, 7, 8}) ∪ (S ∩ {9, 10, 11}) := by
    ext p; simp only [mem_union, mem_inter, mem_insert, mem_singleton]
    fin_cases p <;> tauto
  have h1 := indep_tri_card S (hadj_step 0 1 rfl) (show ¬ ((0 : Fin 12) ∈ S ∧ (2 : Fin 12) ∈ S) from hadj_match 0) (hadj_step 1 2 rfl)
  have h2 := indep_tri_card S (hadj_step 3 4 rfl) (show ¬ ((3 : Fin 12) ∈ S ∧ (5 : Fin 12) ∈ S) from hadj_match 3) (hadj_step 4 5 rfl)
  have h3 := indep_tri_card S (hadj_step 6 7 rfl) (show ¬ ((6 : Fin 12) ∈ S ∧ (8 : Fin 12) ∈ S) from hadj_match 6) (hadj_step 7 8 rfl)
  have h4 := indep_tri_card S (hadj_step 9 10 rfl) (show ¬ ((9 : Fin 12) ∈ S ∧ (11 : Fin 12) ∈ S) from hadj_match 9) (hadj_step 10 11 rfl)
  calc S.card
      = ((S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5}) ∪ (S ∩ {6, 7, 8}) ∪ (S ∩ {9, 10, 11})).card := by
        rw [← huniv]
    _ ≤ ((S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5}) ∪ (S ∩ {6, 7, 8})).card + (S ∩ {9, 10, 11}).card :=
        card_union_le _ _
    _ ≤ ((S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5})).card + (S ∩ {6, 7, 8}).card + (S ∩ {9, 10, 11}).card :=
        Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ (S ∩ {0, 1, 2}).card + (S ∩ {3, 4, 5}).card + (S ∩ {6, 7, 8}).card + (S ∩ {9, 10, 11}).card :=
        Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
    _ ≤ 4 := by omega

private theorem indep_dia_le (P : Params) (x : Cube P.b) {I : Finset (Vertex P)}
    (hI : IsIndepSet P x I) (g : Fin P.h) :
    (univ.filter fun p : Fin 8 => Vertex.int (.dia g p) ∈ I).card ≤ 3 := by
  let S : Finset (Fin 8) := univ.filter fun p => Vertex.int (.dia g p) ∈ I
  have hadj_step : ∀ p q : Fin 8, p.val + 1 = q.val → ¬ (p ∈ S ∧ q ∈ S) := by
    intro p q hpq ⟨hp, hq⟩
    exact hI _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2
      (path_adj_of_chain_succ P x (.dia g p) (.dia g q) (by simp [toChain]; omega))
  have hadj_match : ∀ p : Fin 8, ¬ (p ∈ S ∧ diaMatch p ∈ S) := by
    intro p ⟨hp, hq⟩
    exact hI _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2
      (Or.inr (Or.inr (Or.inr ⟨.dia g p, rfl, rfl⟩)))
  have h34 := hadj_step 3 4 rfl
  have h012 := indep_tri_card S (hadj_step 0 1 rfl) (show ¬ ((0 : Fin 8) ∈ S ∧ (2 : Fin 8) ∈ S) from hadj_match 0) (hadj_step 1 2 rfl)
  have h567 := indep_tri_card S (hadj_step 5 6 rfl) (show ¬ ((5 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S) from hadj_match 5) (hadj_step 6 7 rfl)
  by_cases h3 : (3 : Fin 8) ∈ S
  · have h4 : (4 : Fin 8) ∉ S := fun h4 => h34 ⟨h3, h4⟩
    have hsub : S ⊆ (S ∩ {0, 1, 2}) ∪ {3} ∪ (S ∩ {5, 6, 7}) := by
      intro p hp
      simp only [mem_union, mem_inter, mem_insert, mem_singleton]
      fin_cases p <;> simp_all
    calc S.card
        ≤ ((S ∩ {0, 1, 2}) ∪ {3} ∪ (S ∩ {5, 6, 7})).card := card_le_card hsub
      _ ≤ ((S ∩ {0, 1, 2}) ∪ {3}).card + (S ∩ {5, 6, 7}).card := card_union_le _ _
      _ ≤ (S ∩ {0, 1, 2}).card + ({3} : Finset (Fin 8)).card + (S ∩ {5, 6, 7}).card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 3 := by simp at h012 h567 ⊢; omega
  · have hsub : S ⊆ (S ∩ {0, 1, 2}) ∪ {4} ∪ (S ∩ {5, 6, 7}) := by
      intro p hp
      simp only [mem_union, mem_inter, mem_insert, mem_singleton]
      fin_cases p <;> simp_all
    calc S.card
        ≤ ((S ∩ {0, 1, 2}) ∪ {4} ∪ (S ∩ {5, 6, 7})).card := card_le_card hsub
      _ ≤ ((S ∩ {0, 1, 2}) ∪ {4}).card + (S ∩ {5, 6, 7}).card := card_union_le _ _
      _ ≤ (S ∩ {0, 1, 2}).card + ({4} : Finset (Fin 8)).card + (S ∩ {5, 6, 7}).card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 3 := by simp at h012 h567 ⊢; omega

private theorem indep_rung_le (P : Params) (x : Cube P.b) {I : Finset (Vertex P)}
    (hI : IsIndepSet P x I) :
    (univ.filter fun p : Fin P.b × Bool => Vertex.rung p.1 p.2 ∈ I).card ≤
      P.b - (if parity x then 1 else 0) := by
  let c : Fin P.b → ℕ := fun i => (univ.filter fun s : Bool => Vertex.rung i s ∈ I).card
  have hsum : (univ.filter fun p : Fin P.b × Bool => Vertex.rung p.1 p.2 ∈ I).card =
      ∑ i : Fin P.b, c i := by
    simp only [c, card_filter]
    rw [Fintype.sum_prod_type]
  rw [hsum]
  have hc_le_one : ∀ i : Fin P.b, i.val ≠ 0 → c i ≤ 1 := by
    intro i hi
    have hne : ¬ (Vertex.rung i false ∈ I ∧ Vertex.rung i true ∈ I) := by
      rintro ⟨hf, ht⟩
      exact hI _ hf _ ht (Or.inr (Or.inl ⟨i, false, Or.inl hi, rfl, rfl⟩))
    have hle : (univ.filter fun s : Bool => Vertex.rung i s ∈ I).card ≤ 1 := by
      have : (univ.filter fun s : Bool => Vertex.rung i s ∈ I) =
          (univ.filter fun s : Bool => Vertex.rung i s ∈ I) ∩ {false, true} := by
        ext s; cases s <;> simp
      rw [this]
      exact indep_edge_card _ (by simp [hne])
    exact hle
  let z0 : Fin P.b := ⟨0, P.b_pos⟩
  by_cases hboth : Vertex.rung z0 false ∈ I ∧ Vertex.rung z0 true ∈ I
  · -- Taking both ends of rung 0 empties both neighbouring rungs `nextRung z0` and `prevRung z0`.
    have hnext0 : c (nextRung P z0) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hmem
      have hsrc : Vertex.rung z0 (xor s (x z0)) ∈ I := by
        cases xor s (x z0)
        · exact hboth.1
        · exact hboth.2
      have hadj : twistedLadder P x (.rung z0 (xor s (x z0))) (.rung (nextRung P z0) s) := by
        refine Or.inl ⟨z0, xor s (x z0), Or.inl ⟨rfl, ?_⟩⟩
        have hs : xor (xor s (x z0)) (x z0) = s := by cases s <;> cases x z0 <;> rfl
        rw [hs]
      exact hI _ hsrc _ hmem hadj
    have hprev0 : c (prevRung P z0) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hmem
      have hdst : Vertex.rung z0 (xor s (x (prevRung P z0))) ∈ I := by
        cases xor s (x (prevRung P z0))
        · exact hboth.1
        · exact hboth.2
      have hadj : twistedLadder P x (.rung (prevRung P z0) s)
          (.rung z0 (xor s (x (prevRung P z0)))) := by
        refine Or.inl ⟨prevRung P z0, s, Or.inl ⟨rfl, ?_⟩⟩
        rw [nextRung_prevRung]
      exact hI _ hmem _ hdst hadj
    have h01 : z0 ≠ nextRung P z0 := (nextRung_ne_self P z0).symm
    have h02 : z0 ≠ prevRung P z0 := (prevRung_ne_self P z0).symm
    have h12 : nextRung P z0 ≠ prevRung P z0 := nextRung_ne_prevRung P z0
    let T : Finset (Fin P.b) := {z0, nextRung P z0, prevRung P z0}
    have hTcard : T.card = 3 := by
      simp only [T]
      rw [card_insert_of_notMem (by simp [h01, h02]),
          card_insert_of_notMem (by simp [h12]), card_singleton]
    have hsumT : ∑ i ∈ T, c i ≤ 2 := by
      simp only [T]
      rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton,
          hnext0, hprev0]
      have : c z0 ≤ 2 := (card_le_univ _).trans (by simp)
      omega
    have hsumRest : ∑ i ∈ univ \ T, c i ≤ (univ \ T).card := by
      calc ∑ i ∈ univ \ T, c i
          ≤ ∑ _i ∈ univ \ T, 1 := by
            apply sum_le_sum; intro i hi
            have hne : i ≠ z0 := by
              intro h; subst h; exact (mem_sdiff.mp hi).2 (by simp [T])
            exact hc_le_one i (fun h0 => hne (Fin.ext h0))
        _ = (univ \ T).card := by simp
    have hsplit : ∑ i : Fin P.b, c i = (∑ i ∈ T, c i) + (∑ i ∈ univ \ T, c i) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
    have hrestCard : (univ \ T).card = P.b - 3 := by
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTcard]
    have hb := P.b_ge_four
    cases parity x <;> simp <;> omega
  · -- `c i ≤ 1` for every rung `i`.
    have hc_all : ∀ i : Fin P.b, c i ≤ 1 := by
      intro i
      by_cases hi : i.val = 0
      · have : i = z0 := Fin.ext hi
        subst this
        have hcap : (univ.filter fun s : Bool => Vertex.rung z0 s ∈ I) =
            (univ.filter fun s : Bool => Vertex.rung z0 s ∈ I) ∩ {false, true} := by
          ext s; cases s <;> simp
        change (univ.filter fun s : Bool => Vertex.rung z0 s ∈ I).card ≤ 1
        rw [hcap]
        exact indep_edge_card _ (by simp [hboth])
      · exact hc_le_one i hi
    have hle_b : ∑ i : Fin P.b, c i ≤ P.b := by
      calc ∑ i : Fin P.b, c i ≤ ∑ _i : Fin P.b, 1 := sum_le_sum fun i _ => hc_all i
        _ = P.b := by simp
    cases hpar : parity x
    · simpa using hle_b
    · -- Odd parity: impossible for every rung to have `c i = 1`.
      simp only [↓reduceIte]
      by_contra hnot
      have heq_b : ∑ i : Fin P.b, c i = P.b := by omega
      have hall1 : ∀ i : Fin P.b, c i = 1 := by
        by_contra hne
        push Not at hne
        obtain ⟨i₀, hi₀⟩ := hne
        have hlt : c i₀ < 1 := Nat.lt_of_le_of_ne (hc_all i₀) hi₀
        have hsum_lt : ∑ i : Fin P.b, c i < ∑ _i : Fin P.b, 1 :=
          sum_lt_sum (fun i _ => hc_all i) ⟨i₀, mem_univ i₀, hlt⟩
        simp at hsum_lt; omega
      have hex : ∀ i : Fin P.b, ∃ s : Bool, Vertex.rung i s ∈ I := fun i => by
        have hpos : 0 < c i := by rw [hall1 i]; decide
        obtain ⟨s, hs⟩ := card_pos.mp hpos
        exact ⟨s, (mem_filter.mp hs).2⟩
      choose s hs using hex
      have hstep : ∀ i : Fin P.b, ((s (nextRung P i)).toNat + (s i).toNat + (x i).toNat) % 2 = 1 := by
        intro i
        have hne : s (nextRung P i) ≠ xor (s i) (x i) := by
          intro h
          have hadj : twistedLadder P x (.rung i (s i)) (.rung (nextRung P i) (s (nextRung P i))) := by
            rw [h]; exact Or.inl ⟨i, s i, Or.inl ⟨rfl, rfl⟩⟩
          exact hI _ (hs i) _ (hs (nextRung P i)) hadj
        cases h1 : s i <;> cases h2 : x i <;> cases h3 : s (nextRung P i) <;>
          simp_all
      have hmod_sum : (∑ i : Fin P.b, ((s (nextRung P i)).toNat + (s i).toNat + (x i).toNat)) % 2 =
          (∑ _i : Fin P.b, 1) % 2 := by
        rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := univ) (f := fun _ => 1)]
        congr 1
        exact sum_congr rfl fun i _ => hstep i
      have hperm : (∑ i : Fin P.b, (s (nextRung P i)).toNat) = ∑ i : Fin P.b, (s i).toNat :=
        Equiv.sum_comp (nextRungEquiv P) (fun i => (s i).toNat)
      have hsplit : (∑ i : Fin P.b, ((s (nextRung P i)).toNat + (s i).toNat + (x i).toNat)) =
          2 * (∑ i : Fin P.b, (s i).toNat) + ∑ i : Fin P.b, (x i).toNat := by
        simp only [sum_add_distrib, hperm]; omega
      rw [hsplit] at hmod_sum
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hmod_sum
      have hbeven := P.b_even
      unfold parity at hpar
      simp only [decide_eq_true_eq] at hpar
      omega

/-- Upper bound on the size of any independent set of `twistedLadder P x`. -/
theorem indep_card_le (P : Params) (x : Cube P.b) {I : Finset (Vertex P)}
    (hI : IsIndepSet P x I) :
    I.card ≤ P.n / 2 - P.d - (if parity x then 1 else 0) := by
  have hsplit : I.card =
      (univ.filter fun p : Fin P.b × Bool => Vertex.rung p.1 p.2 ∈ I).card +
      (∑ k : Fin P.eta, (univ.filter fun p : Fin 6 => Vertex.int (.six k p) ∈ I).card) +
      (∑ g : Fin P.t, (univ.filter fun p : Fin 12 => Vertex.int (.tri g p) ∈ I).card) +
      (∑ g : Fin P.h, (univ.filter fun p : Fin 8 => Vertex.int (.dia g p) ∈ I).card) := by
    have h1 : I.card = ∑ v : Vertex P, if v ∈ I then 1 else 0 := by simp
    rw [h1]
    rw [Fintype.sum_equiv (vertexEquiv P) _
      (fun z => match z with
        | .inl p => if Vertex.rung p.1 p.2 ∈ I then 1 else 0
        | .inr w => if Vertex.int w ∈ I then 1 else 0)
      (by rintro (⟨i, s⟩ | w) <;> rfl)]
    rw [Fintype.sum_sum_type]
    dsimp only
    rw [Fintype.sum_equiv (internalEquiv P) _
      (fun z => match z with
        | .inl p => if Vertex.int (.six p.1 p.2) ∈ I then 1 else 0
        | .inr (.inl p) => if Vertex.int (.tri p.1 p.2) ∈ I then 1 else 0
        | .inr (.inr p) => if Vertex.int (.dia p.1 p.2) ∈ I then 1 else 0)
      (by rintro (⟨k, p⟩ | ⟨g, p⟩ | ⟨g, p⟩) <;> rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, card_filter]
    omega
  rw [hsplit]
  have h1 := indep_rung_le P x hI
  have h2 : (∑ k : Fin P.eta, (univ.filter fun p : Fin 6 => Vertex.int (.six k p) ∈ I).card) ≤
      3 * P.eta - P.e := by
    have hle := sum_le_sum fun k (_ : k ∈ univ) => indep_six_le P x hI k
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hη := P.heta; have he := P.e_le_eta
    have hmul : P.eta * (3 - P.e) ≤ 3 * P.eta - P.e := by
      rcases Nat.eq_zero_or_pos P.eta with h0 | hpos
      · rw [h0]; omega
      · have h1 : P.eta = 1 := by omega
        rw [h1]; omega
    exact hle.trans hmul
  have h3 : (∑ g : Fin P.t, (univ.filter fun p : Fin 12 => Vertex.int (.tri g p) ∈ I).card) ≤
      4 * P.t := by
    calc _ ≤ ∑ _g : Fin P.t, 4 := sum_le_sum fun g _ => indep_tri_le P x hI g
      _ = 4 * P.t := by simp [Nat.mul_comm]
  have h4 : (∑ g : Fin P.h, (univ.filter fun p : Fin 8 => Vertex.int (.dia g p) ∈ I).card) ≤
      3 * P.h := by
    calc _ ≤ ∑ _g : Fin P.h, 3 := sum_le_sum fun g _ => indep_dia_le P x hI g
      _ = 3 * P.h := by simp [Nat.mul_comm]
  have hsum_eq := P.indep_sum_eq
  have hb := P.b_ge_four
  cases hpar : parity x <;> simp [hpar] at h1 ⊢ <;> omega

/-! ### Attaining independent set -/

/-- Prefix side sequence along the ladder starting from `false` (colour A) on rung `0`. -/
def prefixSide (P : Params) (x : Cube P.b) : ℕ → Bool
  | 0 => false
  | k + 1 => !(xor (prefixSide P x k) (x ⟨k % P.b, Nat.mod_lt _ P.b_pos⟩))

private theorem prefixSide_mod2 (P : Params) (x : Cube P.b) :
    ∀ k ≤ P.b, (prefixSide P x k).toNat % 2 =
      (k + ∑ j ∈ Finset.range k, (x ⟨j % P.b, Nat.mod_lt _ P.b_pos⟩).toNat) % 2 := by
  intro k
  induction k with
  | zero => intro _; simp [prefixSide]
  | succ k ih =>
    intro hk
    rw [prefixSide, Finset.sum_range_succ]
    have ih' := ih (by omega)
    cases hp : prefixSide P x k <;> cases hx : x ⟨k % P.b, Nat.mod_lt _ P.b_pos⟩ <;>
      simp [hp] at ih' ⊢ <;> omega

private theorem prefixSide_wrap (P : Params) (x : Cube P.b) (heven : parity x = false) :
    prefixSide P x P.b = false := by
  have hm := prefixSide_mod2 P x P.b le_rfl
  have hsum : (∑ j ∈ Finset.range P.b, (x ⟨j % P.b, Nat.mod_lt _ P.b_pos⟩).toNat) =
      ∑ j : Fin P.b, (x j).toNat := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (x ⟨j % P.b, Nat.mod_lt _ P.b_pos⟩).toNat) P.b]
    apply sum_congr rfl
    intro j _
    congr 2; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt j.isLt
  rw [hsum] at hm
  unfold parity at heven
  simp only [decide_eq_false_iff_not] at heven
  have hbeven := P.b_even
  have hmod0 : (P.b + ∑ j : Fin P.b, (x j).toNat) % 2 = 0 := by omega
  rw [hmod0] at hm
  cases hp : prefixSide P x P.b <;> simp [hp] at hm ⊢

/-- Membership predicate for the attaining independent set on internal vertices. -/
def internalAttain (P : Params) : Internal P → Bool
  | .six _ p => if P.e = 0 then (p = 0 || p = 2 || p = 4) else (p = 0 || p = 3)
  | .tri _ p => p = 0 || p = 3 || p = 6 || p = 9
  | .dia _ p => p = 0 || p = 3 || p = 5

/-- Attaining independent set of `twistedLadder P x` of exact size
    `P.n / 2 - P.d - (if parity x then 1 else 0)`. -/
def attainingIndep (P : Params) (x : Cube P.b) : Finset (Vertex P) :=
  univ.filter fun v =>
    match v with
    | .rung i s => (if parity x then i.val ≠ 0 else True) ∧ s = prefixSide P x i.val
    | .int w => internalAttain P w = true

private theorem fromChain_last_not_attain (P : Params) (hpos : 0 < P.chainLen) :
    internalAttain P (fromChain P ⟨P.chainLen - 1, by omega⟩) = false := by
  unfold fromChain
  split_ifs with h1 h2
  · dsimp only at h1
    have hth : P.t = 0 ∧ P.h = 0 := by unfold Params.chainLen at *; omega
    have hmod : (P.chainLen - 1) % 6 = 5 := by unfold Params.chainLen at *; omega
    by_cases he : P.e = 0 <;> simp [internalAttain, hmod, he]
  · dsimp only at h1 h2
    have hh : P.h = 0 := by unfold Params.chainLen at *; omega
    have hmod : (P.chainLen - 1 - 6 * P.eta) % 12 = 11 := by unfold Params.chainLen at *; omega
    simp [internalAttain, hmod]
  · dsimp only at h1 h2
    have hmod : (P.chainLen - 1 - (6 * P.eta + 12 * P.t)) % 8 = 7 := by
      unfold Params.chainLen at *; omega
    simp [internalAttain, hmod]

private theorem six_attain_step (e : ℕ) (p q : Fin 6) (h : q.val = (p.val + 1) % 6) :
    ¬ ((if e = 0 then (p = 0 || p = 2 || p = 4) else (p = 0 || p = 3)) = true ∧
       (if e = 0 then (q = 0 || q = 2 || q = 4) else (q = 0 || q = 3)) = true) := by
  by_cases he : e = 0 <;> fin_cases p <;> fin_cases q <;> simp_all

private theorem tri_attain_step (p q : Fin 12) (h : q.val = (p.val + 1) % 12) :
    ¬ ((p = 0 || p = 3 || p = 6 || p = 9) = true ∧
       (q = 0 || q = 3 || q = 6 || q = 9) = true) := by
  fin_cases p <;> fin_cases q <;> simp_all

private theorem dia_attain_step (p q : Fin 8) (h : q.val = (p.val + 1) % 8) :
    ¬ ((p = 0 || p = 3 || p = 5) = true ∧
       (q = 0 || q = 3 || q = 5) = true) := by
  fin_cases p <;> fin_cases q <;> simp_all

private theorem chain_step_not_both_attain (P : Params) (k : ℕ) (hk : k + 1 < P.chainLen) :
    ¬ (internalAttain P (fromChain P ⟨k, by omega⟩) = true ∧
       internalAttain P (fromChain P ⟨k + 1, hk⟩) = true) := by
  simp only [fromChain]
  split_ifs
  · exact six_attain_step P.e _ _ (by dsimp; omega)
  · have hA : k % 6 = 5 := by omega
    by_cases he : P.e = 0 <;> simp [internalAttain, hA, he]
  · have hA : k % 6 = 5 := by omega
    by_cases he : P.e = 0 <;> simp [internalAttain, hA, he]
  · omega
  · exact tri_attain_step _ _ (by dsimp; omega)
  · have hA : (k - 6 * P.eta) % 12 = 11 := by omega
    simp [internalAttain, hA]
  · omega
  · omega
  · exact dia_attain_step _ _ (by dsimp; omega)

private theorem matchPartner_not_both_attain (P : Params) (w : Internal P) :
    ¬ (internalAttain P w = true ∧ internalAttain P (matchPartner P w) = true) := by
  cases w with
  | six k p =>
    by_cases he : P.e = 0 <;> fin_cases p <;> simp [internalAttain, matchPartner, sixMatch, he]
  | tri g p =>
    fin_cases p <;> simp [internalAttain, matchPartner, triMatch]
  | dia g p =>
    fin_cases p <;> simp [internalAttain, matchPartner, diaMatch]

theorem attainingIndep_isIndep (P : Params) (x : Cube P.b) :
    IsIndepSet P x (attainingIndep P x) := by
  intro u hu v hv hadj
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  -- Helper for ladder edges
  have hladder : ∀ (i : Fin P.b) (s : Bool),
      ¬ (Vertex.rung i s ∈ attainingIndep P x ∧
         Vertex.rung (nextRung P i) (xor s (x i)) ∈ attainingIndep P x) := by
    intro i s ⟨h1, h2⟩
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    rcases h1' with ⟨hp1, hs1⟩
    rcases h2' with ⟨hp2, hs2⟩
    by_cases hlast : i.val + 1 = P.b
    · have hnext0 : (nextRung P i).val = 0 := by simp [nextRung, hlast]
      rw [hnext0] at hp2 hs2
      cases hpar : parity x
      · have hwrap := prefixSide_wrap P x hpar
        have hstep : prefixSide P x P.b = !(xor (prefixSide P x i.val) (x i)) := by
          conv_lhs => rw [← hlast]
          rw [prefixSide]
          have hi_eq : (⟨i.val % P.b, Nat.mod_lt _ P.b_pos⟩ : Fin P.b) = i :=
            Fin.ext (Nat.mod_eq_of_lt i.isLt)
          rw [hi_eq]
        rw [hwrap, ← hs1] at hstep
        simp [prefixSide] at hs2
        rw [hs2] at hstep
        cases xor s (x i) <;> simp at hstep
      · simp [hpar] at hp2
    · have hnext : (nextRung P i).val = i.val + 1 := by
        simp [nextRung, Nat.mod_eq_of_lt (by omega : i.val + 1 < P.b)]
      rw [hnext, prefixSide] at hs2
      have hi_eq : (⟨i.val % P.b, Nat.mod_lt _ P.b_pos⟩ : Fin P.b) = i := by
        apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt i.isLt
      rw [hi_eq, ← hs1] at hs2
      cases xor s (x i) <;> simp at hs2
  rcases hadj with ⟨i, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, s, _, rfl, rfl⟩ | hpath | ⟨w, rfl, rfl⟩
  · exact hladder i s ⟨hu, hv⟩
  · exact hladder i s ⟨hv, hu⟩
  · rcases hu' with ⟨_, hs1⟩; rcases hv' with ⟨_, hs2⟩
    rw [hs1] at hs2; cases prefixSide P x i.val <;> simp at hs2
  · rcases hpath with ⟨hpos, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp [prefixSide] at hu'
    · simp [prefixSide] at hv'
    · dsimp only at hu'; rw [fromChain_last_not_attain P hpos] at hu'; simp at hu'
    · dsimp only at hv'; rw [fromChain_last_not_attain P hpos] at hv'; simp at hv'
    · exact chain_step_not_both_attain P k hk ⟨hu', hv'⟩
    · exact chain_step_not_both_attain P k hk ⟨hv', hu'⟩
  · exact matchPartner_not_both_attain P w ⟨hu', hv'⟩

theorem attainingIndep_card (P : Params) (x : Cube P.b) :
    (attainingIndep P x).card = P.n / 2 - P.d - (if parity x then 1 else 0) := by
  have h1 : (attainingIndep P x).card = ∑ v : Vertex P, if v ∈ attainingIndep P x then 1 else 0 := by
    simp
  rw [h1]
  rw [Fintype.sum_equiv (vertexEquiv P) _
    (fun z => match z with
      | .inl p => if Vertex.rung p.1 p.2 ∈ attainingIndep P x then 1 else 0
      | .inr w => if Vertex.int w ∈ attainingIndep P x then 1 else 0)
    (by rintro (⟨i, s⟩ | w) <;> rfl)]
  rw [Fintype.sum_sum_type]
  dsimp only
  rw [Fintype.sum_equiv (internalEquiv P) _
    (fun z => match z with
      | .inl p => if internalAttain P (.six p.1 p.2) = true then 1 else 0
      | .inr (.inl p) => if internalAttain P (.tri p.1 p.2) = true then 1 else 0
      | .inr (.inr p) => if internalAttain P (.dia p.1 p.2) = true then 1 else 0)
    (by rintro (⟨k, p⟩ | ⟨g, p⟩ | ⟨g, p⟩) <;> simp [attainingIndep, internalEquiv])]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hrung : (∑ i : Fin P.b, ∑ s : Bool,
      if Vertex.rung i s ∈ attainingIndep P x then 1 else 0) =
      P.b - (if parity x then 1 else 0) := by
    have hinner : ∀ i : Fin P.b,
        (∑ s : Bool, if Vertex.rung i s ∈ attainingIndep P x then 1 else 0) =
        if (if parity x then i.val ≠ 0 else True) then 1 else 0 := by
      intro i
      simp only [attainingIndep, mem_filter, mem_univ, true_and]
      cases hpar : parity x <;> cases hps : prefixSide P x i.val <;>
        by_cases hi0 : i.val = 0 <;> simp [hi0]
    simp only [hinner]
    cases parity x
    · simp
    · simp only [↓reduceIte]
      have hcard : (∑ i : Fin P.b, if i.val ≠ 0 then 1 else 0) =
          (univ.erase (⟨0, P.b_pos⟩ : Fin P.b)).card := by
        rw [← card_filter]
        congr 1; ext i; simp [Fin.ext_iff]
      rw [hcard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hsix : (∑ k : Fin P.eta, ∑ p : Fin 6,
      if internalAttain P (.six k p) = true then 1 else 0) = 3 * P.eta - P.e := by
    have hinner : ∀ k : Fin P.eta,
        (∑ p : Fin 6, if internalAttain P (.six k p) = true then 1 else 0) = 3 - P.e := by
      intro k
      by_cases he : P.e = 0
      · simp [internalAttain, he]; decide
      · have he1 : P.e = 1 := by have := P.e_le_one; omega
        simp [internalAttain, he1]; decide
    simp only [hinner, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hη := P.heta; have he := P.e_le_eta
    cases hη0 : P.eta
    · simp_all
    · have : P.eta = 1 := by omega
      simp_all
  have htri : (∑ g : Fin P.t, ∑ p : Fin 12,
      if internalAttain P (.tri g p) = true then 1 else 0) = 4 * P.t := by
    have hinner : ∀ g : Fin P.t,
        (∑ p : Fin 12, if internalAttain P (.tri g p) = true then 1 else 0) = 4 := by
      intro _; simp [internalAttain]; decide
    simp [hinner, Nat.mul_comm]
  have hdia : (∑ g : Fin P.h, ∑ p : Fin 8,
      if internalAttain P (.dia g p) = true then 1 else 0) = 3 * P.h := by
    have hinner : ∀ g : Fin P.h,
        (∑ p : Fin 8, if internalAttain P (.dia g p) = true then 1 else 0) = 3 := by
      intro _; simp [internalAttain]; decide
    simp [hinner, Nat.mul_comm]
  rw [hrung, hsix, htri, hdia]
  have hsum_eq := P.indep_sum_eq
  have hb := P.b_ge_four
  cases parity x <;> simp <;> omega

/-- Exact independence number of `twistedLadder P x`:
    `α(G_x) = n / 2 - d - (if parity x then 1 else 0)`. -/
theorem twistedLadder_indep_num (P : Params) (x : Cube P.b) :
    (∀ I, IsIndepSet P x I → I.card ≤ P.n / 2 - P.d - (if parity x then 1 else 0)) ∧
    (∃ I, IsIndepSet P x I ∧ I.card = P.n / 2 - P.d - (if parity x then 1 else 0)) :=
  ⟨fun _ hI => indep_card_le P x hI,
   ⟨attainingIndep P x, attainingIndep_isIndep P x, attainingIndep_card P x⟩⟩

private theorem isVertexCover_iff_compl_indep (P : Params) (x : Cube P.b)
    (C : Finset (Vertex P)) :
    IsVertexCover P x C ↔ IsIndepSet P x (univ \ C) := by
  constructor
  · intro hC u hu v hv hadj
    have hu' : u ∉ C := (mem_sdiff.mp hu).2
    have hv' : v ∉ C := (mem_sdiff.mp hv).2
    rcases hC u v hadj with h | h <;> contradiction
  · intro hI u v hadj
    by_contra h
    push Not at h
    exact hI u (mem_sdiff.mpr ⟨mem_univ u, h.1⟩) v (mem_sdiff.mpr ⟨mem_univ v, h.2⟩) hadj

/-- Exact minimum vertex cover size of `twistedLadder P x`:
    `τ(G_x) = n / 2 + d + (if parity x then 1 else 0)`.
    In particular `τ(G_x) ≤ n / 2 + d` iff `parity x = false` (even parity). -/
theorem twistedLadder_vertex_cover (P : Params) (x : Cube P.b) :
    (∀ C, IsVertexCover P x C → P.n / 2 + P.d + (if parity x then 1 else 0) ≤ C.card) ∧
    (∃ C, IsVertexCover P x C ∧ C.card = P.n / 2 + P.d + (if parity x then 1 else 0)) ∧
    ((∃ C, IsVertexCover P x C ∧ C.card ≤ P.n / 2 + P.d) ↔ parity x = false) := by
  have hcard_compl : ∀ C : Finset (Vertex P), C.card + (univ \ C).card = P.n := fun C => by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, card_vertex]
    have hle : C.card ≤ P.n := by rw [← card_vertex]; exact card_le_univ C
    omega
  have hhalf : 2 * (P.n / 2) = P.n := by unfold Params.n; omega
  have hind := P.indep_pos
  have hlb : ∀ C, IsVertexCover P x C → P.n / 2 + P.d + (if parity x then 1 else 0) ≤ C.card := by
    intro C hC
    have hI := indep_card_le P x ((isVertexCover_iff_compl_indep P x C).mp hC)
    have hc := hcard_compl C
    cases hpar : parity x <;> simp [hpar] at hI ⊢ <;> omega
  have hub : ∃ C, IsVertexCover P x C ∧ C.card = P.n / 2 + P.d + (if parity x then 1 else 0) := by
    refine ⟨univ \ attainingIndep P x, ?_, ?_⟩
    · rw [isVertexCover_iff_compl_indep, Finset.sdiff_sdiff_eq_self (subset_univ _)]
      exact attainingIndep_isIndep P x
    · have hc := hcard_compl (univ \ attainingIndep P x)
      rw [Finset.sdiff_sdiff_eq_self (subset_univ _), attainingIndep_card] at hc
      cases hpar : parity x <;> simp [hpar] at hc ⊢ <;> omega
  refine ⟨hlb, hub, ?_⟩
  constructor
  · rintro ⟨C, hC, hle⟩
    have hge := hlb C hC
    cases hpar : parity x <;> simp [hpar] at hge ⊢; omega
  · intro heven
    obtain ⟨C, hC, hcard⟩ := hub
    exact ⟨C, hC, by simp [heven] at hcard; omega⟩

/-! ### Edge OR `F_{G_x}` and masked `F_{G_x}^*` as OR-of-literals queries -/

/-- Edge OR `F_{G_x}` evaluated at guard bit `g` and vertex-label truth values `U`.
    For fixed data bits `X` (and mask `Y` for `F_{G_x}^*`), `U v = decide (S v ⊆ X)`
    (respectively `U v = decide (S v ⊆ X ∩ Y)`). -/
def edgeOR (P : Params) (x : Cube P.b) (g : Bool) (U : Vertex P → Bool) : Bool :=
  g && decide (∃ u v : Vertex P, twistedLadder P x u v ∧ U u = true ∧ U v = true)

/-- Label-based `F_{G_x}(g, X)` for vertex label supports `S : Vertex P → Finset D`. -/
def edgeORLabel {D : Type} [DecidableEq D] (P : Params) (x : Cube P.b)
    (S : Vertex P → Finset D) (g : Bool) (X : Finset D) : Bool :=
  edgeOR P x g (fun v => decide (S v ⊆ X))

/-- Masked label-based `F_{G_x}^*(g, X, Y) = F_{G_x}(g, X ∩ Y)`. -/
def maskedEdgeORLabel {D : Type} [DecidableEq D] (P : Params) (x : Cube P.b)
    (S : Vertex P → Finset D) (g : Bool) (X Y : Finset D) : Bool :=
  edgeORLabel P x S g (X ∩ Y)

def parallelHit (P : Params) (U : Vertex P → Bool) (i : Fin P.b) : Bool :=
  (U (.rung i false) && U (.rung (nextRung P i) false)) ||
  (U (.rung i true)  && U (.rung (nextRung P i) true))

def crossedHit (P : Params) (U : Vertex P → Bool) (i : Fin P.b) : Bool :=
  (U (.rung i false) && U (.rung (nextRung P i) true)) ||
  (U (.rung i true)  && U (.rung (nextRung P i) false))

def hasFixedHit (P : Params) (U : Vertex P → Bool) : Bool :=
  decide (∃ u v : Vertex P, fixedAdj P u v ∧ U u = true ∧ U v = true)

/-- Explicit `Multi.QueryTail.Query P.b` (OR of literals of `x` and constants)
    computing `edgeOR P x g U`. -/
def edgeORQuery (P : Params) (g : Bool) (U : Vertex P → Bool) : Query P.b :=
  if !g then .stop false
  else if hasFixedHit P U then .stop true
  else
    (List.finRange P.b).foldr
      (fun i acc =>
        let acc₁ := if crossedHit P U i then .lit i true acc else acc
        if parallelHit P U i then .lit i false acc₁ else acc₁)
      (.stop false)

private theorem evalQuery_foldr (P : Params) (U : Vertex P → Bool) (x : Cube P.b)
    (L : List (Fin P.b)) :
    evalQuery
      (L.foldr
        (fun i acc =>
          let acc₁ := if crossedHit P U i then .lit i true acc else acc
          if parallelHit P U i then .lit i false acc₁ else acc₁)
        (.stop false)) x = true ↔
    ∃ i ∈ L, (parallelHit P U i = true ∧ x i = false) ∨
             (crossedHit P U i = true ∧ x i = true) := by
  induction L with
  | nil => simp [evalQuery]
  | cons i L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hp : parallelHit P U i = true <;> by_cases hc : crossedHit P U i = true <;>
      simp [hp, hc, evalQuery, ih]
    · cases hx : x i <;> simp

/-- For every fixed evaluation of the guard `g` and vertex labels `U`,
    the edge OR `F_{G_x}` (and hence masked `F_{G_x}^*`) is a single OR of literals
    of the `b` switch bits `x` and constants (`Multi.QueryTail.Query P.b`). -/
theorem twistedLadder_edge_or_is_literal_or (P : Params) (g : Bool) (U : Vertex P → Bool)
    (x : Cube P.b) :
    evalQuery (edgeORQuery P g U) x = edgeOR P x g U := by
  cases g
  · simp [edgeORQuery, evalQuery, edgeOR]
  · simp only [edgeORQuery, Bool.not_true, Bool.false_eq_true, ↓reduceIte, edgeOR, Bool.true_and]
    by_cases hf : hasFixedHit P U = true
    · rw [ite_eq_left hf]
      simp only [evalQuery]
      symm
      rw [decide_eq_true_iff]
      simp only [hasFixedHit, decide_eq_true_eq] at hf
      obtain ⟨u, v, hfix, hu, hv⟩ := hf
      exact ⟨u, v, Or.inr hfix, hu, hv⟩
    · rw [ite_eq_right hf]
      apply Bool.eq_iff_iff.mpr
      rw [evalQuery_foldr, decide_eq_true_iff]
      have hnofix : ¬ ∃ u v : Vertex P, fixedAdj P u v ∧ U u = true ∧ U v = true := by
        simpa [hasFixedHit] using hf
      constructor
      · rintro ⟨i, _, ⟨hp, hx⟩ | ⟨hc, hx⟩⟩
        · simp only [parallelHit, Bool.or_eq_true, Bool.and_eq_true] at hp
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨.rung i false, .rung (nextRung P i) false,
              Or.inl ⟨i, false, Or.inl ⟨rfl, by simp [hx]⟩⟩, h1, h2⟩
          · exact ⟨.rung i true, .rung (nextRung P i) true,
              Or.inl ⟨i, true, Or.inl ⟨rfl, by simp [hx]⟩⟩, h1, h2⟩
        · simp only [crossedHit, Bool.or_eq_true, Bool.and_eq_true] at hc
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨.rung i false, .rung (nextRung P i) true,
              Or.inl ⟨i, false, Or.inl ⟨rfl, by simp [hx]⟩⟩, h1, h2⟩
          · exact ⟨.rung i true, .rung (nextRung P i) false,
              Or.inl ⟨i, true, Or.inl ⟨rfl, by simp [hx]⟩⟩, h1, h2⟩
      · rintro ⟨u, v, hadj, hu, hv⟩
        rcases hadj with ⟨i, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hfix
        · refine ⟨i, List.mem_finRange i, ?_⟩
          cases hx : x i <;> cases s <;> simp_all [parallelHit, crossedHit]
        · refine ⟨i, List.mem_finRange i, ?_⟩
          cases hx : x i <;> cases s <;> simp_all [parallelHit, crossedHit]
        · exact absurd ⟨u, v, hfix, hu, hv⟩ hnofix

theorem twistedLadder_masked_edge_or_is_literal_or {D : Type} [DecidableEq D]
    (P : Params) (S : Vertex P → Finset D) (g : Bool) (X Y : Finset D) (x : Cube P.b) :
    evalQuery (edgeORQuery P g (fun v => decide (S v ⊆ X ∩ Y))) x =
      maskedEdgeORLabel P x S g X Y :=
  twistedLadder_edge_or_is_literal_or P g (fun v => decide (S v ⊆ X ∩ Y)) x

/-! ### End-to-end Theorem 12 adaptive query bias on the twisted-ladder family -/

/-- An adaptive tree of at most `p` evaluations of `edgeOR P x g U`
    (which subsumes arbitrary evaluations of `F_{G_x}` and masked `F_{G_x}^*`). -/
inductive EdgeORTree (P : Params) : ℕ → Type where
  | leaf (v : Bool) : EdgeORTree P 0
  | branch {p : ℕ} (g : Bool) (U : Vertex P → Bool)
      (next : Bool → EdgeORTree P p) : EdgeORTree P (p + 1)

def evalEdgeORTree (P : Params) : ∀ {p : ℕ}, EdgeORTree P p → Cube P.b → Bool
  | _, .leaf v, _ => v
  | _, .branch g U next, x => evalEdgeORTree P (next (edgeOR P x g U)) x

def compileEdgeORTree (P : Params) : ∀ {p : ℕ}, EdgeORTree P p → QueryTree P.b p
  | _, .leaf v => .leaf v
  | _, .branch g U next => .branch (edgeORQuery P g U) fun v => compileEdgeORTree P (next v)

theorem evalTree_compileEdgeORTree (P : Params) {p : ℕ} (t : EdgeORTree P p) (x : Cube P.b) :
    evalTree (compileEdgeORTree P t) x = evalEdgeORTree P t x := by
  induction t with
  | leaf v => rfl
  | branch g U next ih =>
    simp only [compileEdgeORTree, evalTree, evalEdgeORTree,
      twistedLadder_edge_or_is_literal_or, ih]

/-- Theorem 12 end-to-end: for the twisted-ladder family `twistedLadder P x` (`x : Cube P.b`),
    every graph is connected, properly 4-coloured, simple, and cubic, with
    `τ(G_x) ≤ n / 2 + d ↔ parity x = false`; and for any `M ≥ 1` output bits each computed by
    an adaptive tree of at most `p` (`1 ≤ p ≤ b`) evaluations of `F_{G_x}` / `F_{G_x}^*`
    and any collection `S` of `K ≥ 1` output strings,
    `|Pr_even(Y ∈ S) - Pr_odd(Y ∈ S)| ≤ (16 p log₂(2 K b / p) + 9 p + 8 log₂ M) / b`. -/
theorem theorem12_adaptive_ladder_bias (P : Params) (p : ℕ) (hp : 1 ≤ p) (hpb : p ≤ P.b)
    (ts : List (EdgeORTree P p)) (hts : ts ≠ [])
    (S : Finset (List Bool)) (hS : S.Nonempty) :
    (∀ x : Cube P.b,
      (∀ u, ¬ twistedLadder P x u u) ∧
      (∀ u v, twistedLadder P x u v → twistedLadder P x v u) ∧
      (∀ u, degree P x u = 3) ∧
      (∀ u v, twistedLadder P x u v → color P u ≠ color P v) ∧
      (∀ u v, Reach P x u v) ∧
      ((∃ C, IsVertexCover P x C ∧ C.card ≤ P.n / 2 + P.d) ↔ parity x = false)) ∧
    (let A : Finset (Cube P.b) :=
        univ.filter fun x => (ts.map fun t => evalEdgeORTree P t x) ∈ S
     |prob false A - prob true A| ≤
       (16 * p * Real.logb 2 (2 * S.card * P.b / p) + 9 * p + 8 * Real.logb 2 ts.length) / P.b) := by
  constructor
  · intro x
    obtain ⟨hirr, hsymm, hdeg⟩ := twistedLadder_simple_cubic P x
    obtain ⟨hcol, _⟩ := twistedLadder_proper_coloring P x
    have hconn := twistedLadder_connected P x
    obtain ⟨_, _, hvc⟩ := twistedLadder_vertex_cover P x
    exact ⟨hirr, hsymm, hdeg, hcol, hconn, hvc⟩
  · intro A
    let qts : List (QueryTree P.b p) := ts.map (compileEdgeORTree P)
    have hqts : qts ≠ [] := by simp [qts, hts]
    have hbias := adaptive_query_bias P.b_pos p hp hpb qts hqts S hS
    have hAeq : accepted (qts.map compileTree) S = A := by
      ext x
      simp only [accepted, A, mem_filter, mem_univ, true_and, output_compileTree]
      simp [qts, Function.comp_def, evalTree_compileEdgeORTree]
    dsimp only at hbias
    rw [hAeq] at hbias
    simpa [qts] using hbias

end Multi.TwistedLadder
