module

public import Thm6_Core

/-!
# Theorem 6: the AND layer of a choice of products

Given a base net with coefficient gates `coefs` and row gates `rows1`, `rows2`,
and a choice `sel i j` of a pair of rows for every entry `i` and factor
`j < k`, `andLayer` is the layer of `2^k` ANDs per entry obtained by expanding
`L_i(Y) ∏_j (ρ¹_{ij}(x) + ρ²_{ij}(x))`. `andLayer_spec` gives the shape demanded
by `ProductsExist`/`StarExists`, and `andLayer_out` evaluates the output:

`P(x, Y) = ⊕_i L_i(Y) ∧ ∏_{j<k} (ρ¹_{ij}(x) ⊕ ρ²_{ij}(x))`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset

noncomputable section

namespace Thm6

theorem xorL_append (l l' : List Bool) : xorL (l ++ l') = xor (xorL l) (xorL l') := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem xorL_map_and {α : Type} (L : List α) (f : α → Bool) (t : Bool) :
    xorL (L.map fun c => f c && t) = (xorL (L.map f) && t) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, xorL_cons, ih]
    cases f a <;> cases xorL (L.map f) <;> cases t <;> rfl

theorem all_congr' {α : Type} (L : List α) (f g : α → Bool) (h : ∀ x ∈ L, f x = g x) :
    L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `∏_{j<k} (a_j + c_j) = ∑_{q < 2^k} ∏_{j<k} (a_j if bit j of q, else c_j)` over `F_2`. -/
theorem xorL_expand (k : ℕ) (a c : ℕ → Bool) :
    xorL ((List.range (2 ^ k)).map fun q =>
      (List.range k).all fun j => if q.testBit j then a j else c j) =
      (List.range k).all fun j => xor (a j) (c j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : List.range (2 ^ (k + 1)) =
        List.range (2 ^ k) ++ (List.range (2 ^ k)).map (2 ^ k + ·) := by
      rw [pow_succ, Nat.mul_two, List.range_add]
    have h1 : ∀ q ∈ List.range (2 ^ k),
        ((List.range (k + 1)).all fun j => if q.testBit j then a j else c j) =
          (((List.range k).all fun j => if q.testBit j then a j else c j) && c k) := by
      intro q hq
      rw [List.range_succ, List.all_append]
      have : q.testBit k = false := Nat.testBit_lt_two_pow (List.mem_range.mp hq)
      simp [this]
    have h2 : ∀ q ∈ List.range (2 ^ k),
        ((fun q => (List.range (k + 1)).all fun j => if q.testBit j then a j else c j) ∘
          (2 ^ k + ·)) q =
          (((List.range k).all fun j => if q.testBit j then a j else c j) && a k) := by
      intro q hq
      simp only [Function.comp]
      rw [List.range_succ, List.all_append]
      have hk : (2 ^ k + q).testBit k = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (List.mem_range.mp hq)]
        rfl
      have hj : ∀ j ∈ List.range k, (if (2 ^ k + q).testBit j then a j else c j) =
          (if q.testBit j then a j else c j) := fun j hj => by
        rw [Nat.testBit_two_pow_add_gt (List.mem_range.mp hj)]
      rw [all_congr' _ _ _ hj]
      simp [hk]
    rw [hsplit, List.map_append, xorL_append, List.map_map, List.map_congr_left h1,
      List.map_congr_left h2, xorL_map_and, xorL_map_and, ih, List.range_succ, List.all_append]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    generalize ((List.range k).all fun j => xor (a j) (c j)) = Q
    cases Q <;> cases a k <;> cases c k <;> rfl

theorem xorL_range_mul (I K : ℕ) (hK : 0 < K) (F : ℕ → ℕ → Bool) :
    xorL ((List.range (I * K)).map fun q => F (q / K) (q % K)) =
      xorL ((List.range I).map fun i => xorL ((List.range K).map fun c => F i c)) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, xorL_append, ih, List.range_succ,
      List.map_append, xorL_append, List.map_map]
    congr 1
    simp only [List.map_cons, List.map_nil, xorL_cons, xorL_nil, Bool.xor_false]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hc' : c < K := List.mem_range.mp hc
    simp only [Function.comp]
    have e1 : (I * K + c) / K = I := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hc', Nat.zero_add]
    have e2 : (I * K + c) % K = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
    rw [e1, e2]

/-- The ANDs of entry `q / 2^k`: the coefficient, and for each factor the row
of the first or of the second map according to the bits of `q % 2^k`. -/
def andLayer (k : ℕ) (coefs rows1 rows2 : List ℕ) (sel : ℕ → ℕ → ℕ × ℕ) (q : ℕ) : List ℕ :=
  coefs.getD (q / 2 ^ k) 0 ::
    (List.range k).map fun j =>
      if (q % 2 ^ k).testBit j then rows1.getD (sel (q / 2 ^ k) j).1 0
      else rows2.getD (sel (q / 2 ^ k) j).2 0

theorem getD_mem (l : List ℕ) {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem andLayer_spec (k : ℕ) (coefs rows1 rows2 : List ℕ) (sel : ℕ → ℕ → ℕ × ℕ)
    (hsel : ∀ i j, (sel i j).1 < rows1.length ∧ (sel i j).2 < rows2.length) :
    ∀ q < coefs.length * 2 ^ k, ∃ c ∈ coefs, ∃ rest : List ℕ,
      andLayer k coefs rows1 rows2 sel q = c :: rest ∧ rest.length ≤ k ∧
        ∀ s ∈ rest, s ∈ rows1 ∨ s ∈ rows2 := by
  intro q hq
  have hi : q / 2 ^ k < coefs.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
  refine ⟨_, getD_mem coefs hi, _, rfl, by simp, fun s hs => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
  split_ifs
  · exact Or.inl (getD_mem rows1 (hsel _ _).1)
  · exact Or.inr (getD_mem rows2 (hsel _ _).2)

variable {b B : ℕ}

/-- The output of the net with the AND layer of a choice of products. -/
theorem andLayer_out (N : Net b B) (k : ℕ) (coefs rows1 rows2 : List ℕ) (sel : ℕ → ℕ → ℕ × ℕ)
    (x : LookupInput b B) :
    (N.withAnds (coefs.length * 2 ^ k) (andLayer k coefs rows1 rows2 sel)).val x 5 0 =
      xorL ((List.range coefs.length).map fun i =>
        (N.val x 3 (coefs.getD i 0) && (List.range k).all fun j =>
          xor (N.val x 3 (rows1.getD (sel i j).1 0)) (N.val x 3 (rows2.getD (sel i j).2 0)))) := by
  set N' := N.withAnds (coefs.length * 2 ^ k) (andLayer k coefs rows1 rows2 sel) with hN'
  have hw : N'.width 4 = coefs.length * 2 ^ k := by simp [hN', Net.withAnds]
  have hv : N'.val x 3 = N.val x 3 := funext fun i => N.withAnds_val _ _ x 3 le_rfl i
  set F : ℕ → ℕ → Bool := fun i q =>
    (((List.range k).all fun j =>
      if q.testBit j then N.val x 3 (rows1.getD (sel i j).1 0)
      else N.val x 3 (rows2.getD (sel i j).2 0)) && N.val x 3 (coefs.getD i 0)) with hF
  have h4 : ∀ q, N'.val x 4 q = F (q / 2 ^ k) (q % 2 ^ k) := by
    intro q
    have hs : N'.src 4 q = andLayer k coefs rows1 rows2 sel q := by simp [hN', Net.withAnds]
    rw [N'.val_and, hs, hv]
    unfold andLayer
    rw [List.all_cons, List.all_map, Bool.and_comm]
    congr 1
    refine all_congr' _ _ _ fun j _ => ?_
    simp only [Function.comp]
    split_ifs <;> rfl
  rw [N'.val_out, hw, List.map_congr_left fun q _ => h4 q,
    xorL_range_mul _ _ (Nat.two_pow_pos k) F]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [hF]
  rw [xorL_map_and, xorL_expand, Bool.and_comm]

end Thm6

end

end SelectiveLookup
