import SpectralTail

namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

variable {X Y : Type}

/-- The transcript selects a node, hence also the next speaker. Both see the leaf. -/
inductive Protocol (X Y : Type) where
  | leaf (value : ℝ)
  | row (q : X → Bool) (yes no : Protocol X Y)
  | col (q : Y → Bool) (yes no : Protocol X Y)

namespace Protocol

def output : Protocol X Y → Matrix X Y ℝ
  | leaf c => Matrix.of fun _ _ => c
  | row q l r => Matrix.of fun x y => if q x then l.output x y else r.output x y
  | col q l r => Matrix.of fun x y => if q y then l.output x y else r.output x y

def cost : Protocol X Y → ℕ
  | leaf _ => 0
  | row _ l r | col _ l r => max l.cost r.cost + 1

private lemma branch_bound [Fintype X] [Fintype Y] {A B : Matrix X Y ℝ} {a b : ℕ}
    (ha : A.rank ≤ 2 ^ a) (hb : B.rank ≤ 2 ^ b) :
    (A + B).rank ≤ 2 ^ (max a b + 1) := by
  rw [pow_succ, mul_two]
  exact (rank_add_le' A B).trans (Nat.add_le_add
    (ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))))

/-- Carry row and column factors down the tree so that each leaf is an outer product. -/
private lemma masked_rank [Fintype X] [Fintype Y] (p : Protocol X Y) (u : X → ℝ) (v : Y → ℝ) :
    (Matrix.of fun x y => u x * p.output x y * v y).rank ≤ 2 ^ p.cost := by
  induction p generalizing u v with
  | leaf c =>
    simpa [Matrix.vecMulVec, output, cost] using
      Matrix.rank_vecMulVec_le (fun x => u x * c) v
  | row q l r hl hr =>
    have e : (Matrix.of fun x y => u x * (row q l r).output x y * v y) =
        (Matrix.of fun x y => (if q x then u x else 0) * l.output x y * v y) +
        (Matrix.of fun x y => (if q x then 0 else u x) * r.output x y * v y) := by
      ext x y
      cases h : q x <;> simp [output, h]
    rw [e, cost]
    exact branch_bound (hl _ _) (hr _ _)
  | col q l r hl hr =>
    have e : (Matrix.of fun x y => u x * (col q l r).output x y * v y) =
        (Matrix.of fun x y => u x * l.output x y * (if q y then v y else 0)) +
        (Matrix.of fun x y => u x * r.output x y * (if q y then 0 else v y)) := by
      ext x y
      cases h : q y <;> simp [output, h]
    rw [e, cost]
    exact branch_bound (hl _ _) (hr _ _)

/-- Send a binary word, then run the continuation indexed by the public word. -/
private theorem transmit {Z : Type} (input : X → Y → Z)
    (node : (Z → Bool) → Protocol X Y → Protocol X Y → Protocol X Y)
    (eval : ∀ q l r x y, (node q l r).output x y =
      if q (input x y) then l.output x y else r.output x y)
    (depth : ∀ q l r, (node q l r).cost = max l.cost r.cost + 1)
    {n k : ℕ} (word : Z → Fin n → Bool) (next : (Fin n → Bool) → Protocol X Y)
    (bound : ∀ w, (next w).cost ≤ k) :
    ∃ p : Protocol X Y, p.cost ≤ n + k ∧
      ∀ x y, p.output x y = (next (word (input x y))).output x y := by
  induction n with
  | zero =>
    refine ⟨next Fin.elim0, by simpa using bound Fin.elim0, fun x y => ?_⟩
    rw [Subsingleton.elim (word (input x y)) (Fin.elim0 : Fin 0 → Bool)]
  | succ n ih =>
    have sub (b : Bool) := ih (fun z => Fin.tail (word z))
      (fun w => next (Fin.cons b w)) (fun _ => bound _)
    obtain ⟨l, hl, el⟩ := sub true
    obtain ⟨r, hr, er⟩ := sub false
    refine ⟨node (fun z => word z 0) l r, by rw [depth]; omega, fun x y => ?_⟩
    rw [eval, el, er]
    cases h : word (input x y) 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [← h, Fin.cons_self_tail]

private theorem send [Fintype X] {n k : ℕ} (cap : Fintype.card X ≤ 2 ^ n)
    (next : X → Protocol X Y) (bound : ∀ x, (next x).cost ≤ k) :
    ∃ p : Protocol X Y, p.cost ≤ n + k ∧ ∀ x y, p.output x y = (next x).output x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨leaf 0, Nat.zero_le _, fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
      (α := X) (β := Fin n → Bool) (by simpa [Fintype.card_fun] using cap)
    simpa only [Function.leftInverse_invFun code.injective _] using
      transmit (fun x _ => x) row (by intros; rfl) (by intros; rfl)
        code (fun w => next (Function.invFun code w)) (fun _ => bound _)

end Protocol

variable [Fintype X] [Fintype Y]

/-- Even for arbitrary real entries both players can send their entire inputs. -/
theorem protocol_exists (A : Matrix X Y ℝ) :
    ∃ d, ∃ p : Protocol X Y, p.output = A ∧ p.cost = d := by
  classical
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨0, .leaf 0, by ext x y; exact isEmptyElim y, rfl⟩
  | inr h =>
    obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
      (α := Y) (β := Fin (Fintype.card Y) → Bool)
      (by simpa [Fintype.card_fun] using (Nat.lt_two_pow_self (n := Fintype.card Y)).le)
    have column (x : X) : ∃ p : Protocol X Y, p.cost ≤ Fintype.card Y ∧
        ∀ a y, p.output a y = A x y := by
      simpa only [Nat.add_zero, Function.leftInverse_invFun code.injective _,
        Protocol.output, Matrix.of_apply] using
        Protocol.transmit (X := X) (k := 0) (fun _ y => y) Protocol.col
          (by intros; rfl) (by intros; rfl) code
          (fun w => .leaf (A x (Function.invFun code w))) (fun _ => le_rfl)
    choose next bound correct using column
    obtain ⟨p, _, hp⟩ := Protocol.send Nat.lt_two_pow_self.le next bound
    exact ⟨_, p, Matrix.ext fun x y => (hp x y).trans (correct x x y), rfl⟩

open Classical in
def commCost (A : Matrix X Y ℝ) : ℕ := Nat.find (protocol_exists A)

theorem optimal_protocol (A : Matrix X Y ℝ) :
    ∃ p : Protocol X Y, p.output = A ∧ p.cost = commCost A := by
  classical
  exact Nat.find_spec (protocol_exists A)

theorem rank_comm (A : Matrix X Y ℝ) : A.rank ≤ 2 ^ commCost A := by
  obtain ⟨p, rfl, hp⟩ := optimal_protocol A
  have e : (Matrix.of fun x y => p.output x y) = p.output := by ext; rfl
  simpa only [one_mul, mul_one, e, hp] using p.masked_rank (fun _ => 1) (fun _ => 1)

theorem positive_comm (A : Matrix X Y ℝ) (h : ¬ ∃ c, ∀ x y, A x y = c) :
    1 ≤ commCost A := by
  obtain ⟨p, rfl, hp⟩ := optimal_protocol A
  rw [← hp]
  cases p with
  | leaf c => exact (h ⟨c, fun _ _ => rfl⟩).elim
  | row | col => simp [Protocol.cost]

theorem send_row (A : Matrix X Y ℝ) {n : ℕ} (cap : Fintype.card X ≤ 2^n)
    (bit : ∀ x y, A x y = 1 ∨ A x y = -1) : commCost A ≤ n+1 := by
  classical
  let next (x : X) : Protocol X Y :=
    .col (fun y => decide (A x y = 1)) (.leaf 1) (.leaf (-1))
  obtain ⟨p, bound, correct⟩ := Protocol.send (k := 1) cap next (fun _ => le_rfl)
  have hp : p.output = A := by
    ext x y
    rw [correct]
    rcases bit x y with h | h <;> norm_num [next, Protocol.output, h]
  exact (Nat.find_min' (protocol_exists A) ⟨p, hp, rfl⟩).trans bound
end
end AffineCoverRank.Flats
