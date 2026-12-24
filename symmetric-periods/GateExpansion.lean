module

public import RootTest
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace SymmetricPeriods
open Finset

variable {I A K : Type} [Field K] {q m n : ℕ}

/-- Term budget for an arbitrary gate, not assumed symmetric. -/
def Cost (q n : ℕ) (f : Finset I → K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → K) (w : J → I → K),
    Fintype.card J ≤ n ∧ (∀ j i, w j i ^ q = 1) ∧
      ∀ B, f B = ∑ j, c j * ∏ i ∈ B, w j i

namespace Cost
variable {f g : Finset I → K}

theorem mono (h : Cost q n f) (le : n ≤ m) : Cost q m f := by
  obtain ⟨J, inst, c, w, bound, hw, eq⟩ := h
  exact ⟨J, inst, c, w, bound.trans le, hw, eq⟩

theorem atom (c : K) (w : I → K) (hw : ∀ i, w i ^ q = 1) :
    Cost q 1 (fun B => c * ∏ i ∈ B, w i) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => w, by simp, fun _ => hw, by simp⟩

theorem const (c : K) : Cost q 1 (fun _ : Finset I => c) := by
  simpa using atom (q := q) c (fun _ : I => 1) (by simp)

theorem add (hf : Cost q n f) (hg : Cost q m g) : Cost q (n+m) (fun B => f B + g B) := by
  obtain ⟨J, inst, c, w, bound, hw, eq⟩ := hf
  obtain ⟨L, inst', d, v, bound', hv, eq'⟩ := hg
  refine ⟨J ⊕ L, inferInstance, Sum.elim c d, Sum.elim w v, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add bound bound'
  · rintro (j|l); exact hw j; exact hv l
  · intro B
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (eq B) (eq' B)

theorem mul (hf : Cost q n f) (hg : Cost q m g) : Cost q (n*m) (fun B => f B * g B) := by
  obtain ⟨J, inst, c, w, bound, hw, eq⟩ := hf
  obtain ⟨L, inst', d, v, bound', hv, eq'⟩ := hg
  refine ⟨J × L, inferInstance, fun z => c z.1 * d z.2, fun z i => w z.1 i * v z.2 i,
    ?_, ?_, ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul bound bound'
  · intro z i; rw [mul_pow, hw, hv, one_mul]
  · intro B
    dsimp only
    rw [eq, eq', Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [prod_mul_distrib]; ring

end Cost

private def jump (a : K) (w : ℕ) (f : ℕ → K) (i : ℕ) :=
  f (i+w) - a^w * f i

private theorem jump_killed (l : List K) (a : K) (f : ℕ → K)
    (kill : contract (a :: l) f = 0) (w : ℕ) : contract l (jump a w f) = 0 := by
  have commute (t : List K) (g : ℕ → K) :
      contract t (jump a w g) = jump a w (contract t g) := by
    induction t generalizing g with
    | nil => rfl
    | cons b t ih =>
      have eq : diff b (jump a w g) = jump a w (diff b g) := by
        funext i
        unfold diff jump
        rw [show i+1+w = i+w+1 by omega]
        ring
      rw [contract, eq, ih, contract]
  rw [contract, contract_diff] at kill
  rw [commute]
  have step (i : ℕ) : contract l f (i+1) = a * contract l f i :=
    sub_eq_zero.mp (congrFun kill i)
  have many (n i : ℕ) : contract l f (i+n) = a^n * contract l f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc, step, ih, pow_succ', mul_assoc]
  funext i
  exact sub_eq_zero.mpr (many w i)

/-- Strip a root difference, then undo it one wire at a time. Multiplying
    by the root raised to a wire bit must not increase the term count. -/
private theorem undo (s : Finset A) (wire : A → Finset I → Bool) (w : A → ℕ) (a : K)
    (bits : ∀ i ∈ s, Cost q m (fun B => ((wire i B).toNat : K)))
    (phase : ∀ i ∈ s, Cost q 1 (fun B => (a ^ w i) ^ (wire i B).toNat)) (f : ℕ → K)
    (next : ∀ k, ∀ t ⊆ s, Cost q n (fun B => jump a k f (∑ i ∈ t, w i * (wire i B).toNat))) :
    Cost q (1 + s.card * (m*n)) (fun B => f (∑ i ∈ s, w i * (wire i B).toNat)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.const (I := I) (q := q) (f 0))
  | @insert i s hi ih =>
    have sub := subset_insert i s
    have prev := ih (fun j hj => bits j (sub hj)) (fun j hj => phase j (sub hj))
      (fun k t ht => next k t (ht.trans sub))
    have h := ((phase i (mem_insert_self ..)).mul prev).add
      ((bits i (mem_insert_self ..)).mul (next (w i) s sub))
    rw [one_mul] at h
    rw [card_insert_of_notMem hi, Nat.succ_mul, ← Nat.add_assoc]
    have eq (B : Finset I) : f (∑ j ∈ insert i s, w j * (wire j B).toNat) =
        (a ^ w i) ^ (wire i B).toNat * f (∑ j ∈ s, w j * (wire j B).toNat) +
        ((wire i B).toNat : K) * jump a (w i) f (∑ j ∈ s, w j * (wire j B).toNat) := by
      rw [sum_insert hi, Nat.add_comm]
      cases wire i B <;> simp [jump]
    simp only [eq]
    exact h

private theorem expand (s : Finset A) (wire : A → Finset I → Bool) (w : A → ℕ) (l : List K)
    (bits : ∀ i ∈ s, Cost q m (fun B => ((wire i B).toNat : K)))
    (phase : ∀ a ∈ l, ∀ i ∈ s, Cost q 1 (fun B => (a ^ w i) ^ (wire i B).toNat))
    (f : ℕ → K) (kill : contract l f = 0) :
    Cost q ((1 + s.card*m)^l.length) (fun B => f (∑ i ∈ s, w i * (wire i B).toNat)) := by
  induction l generalizing s f with
  | nil =>
    change f = 0 at kill
    subst f
    simpa using (Cost.const (I := I) (q := q) (0 : K))
  | cons a l ih =>
    let N := (1 + s.card*m)^l.length
    have next (k : ℕ) (t : Finset A) (ht : t ⊆ s) :
        Cost q N (fun B => jump a k f (∑ i ∈ t, w i * (wire i B).toNat)) := by
      apply (ih t (fun i hi => bits i (ht hi))
        (fun z hz i hi => phase z (List.mem_cons_of_mem _ hz) i (ht hi))
        (jump a k f) (jump_killed l a f kill k)).mono
      exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card ht)) _) _
    apply (undo s wire w a bits (phase a (List.mem_cons_self ..)) f next).mono
    rw [List.length_cons, pow_succ', add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_right (Nat.one_le_pow _ _ (by omega)) _

/-- A period `u*p^b` costs polynomially many terms for fixed modulus.
    At the bottom take `u=q` and literal wires; above it take `u=1`,
    so the phase condition is automatic even for complicated wires. -/
theorem periodic_gate {p u : ℕ} [Fact p.Prime] [CharP K p] {ζ : K}
    (root : IsPrimitiveRoot ζ u) (pos : 0 < u) (b : ℕ) (s : Finset A)
    (wire : A → Finset I → Bool) (w : A → ℕ)
    (bits : ∀ i ∈ s, Cost q m (fun B => ((wire i B).toNat : K)))
    (phase : ∀ a : K, a ^ u = 1 → ∀ i ∈ s, Cost q 1 (fun B => a ^ (wire i B).toNat))
    (f : ℕ → K) (period : ∀ n, f (n + u*p^b) = f n) :
    Cost q ((1 + s.card*m)^(u*p^b)) (fun B => f (∑ i ∈ s, w i * (wire i B).toNat)) := by
  classical
  obtain ⟨l, len, roots, kill⟩ := annihilator root pos b f period
  rw [← len]
  apply expand s wire w l bits _ f kill
  intro a ha i hi
  exact phase (a ^ w i) (by rw [← pow_mul, Nat.mul_comm, pow_mul, roots a ha, one_pow]) i hi

end SymmetricPeriods
