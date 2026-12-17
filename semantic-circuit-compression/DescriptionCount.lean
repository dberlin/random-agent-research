import SemanticCompression
import ReferenceProduct

/-! Count the enlarged reference words and passing gate labels jointly
    on any fixed ordered full binary tree. Gate indices are zero-based
    here: index i is ID i+1 in the note. -/
namespace SemanticCompression.Tree
open References

/-- Replace all flags by the outcome of the postorder reference tests. -/
def annotate (seen : Nat → Bool) : Tree → Nat → Tree
  | leaf, _ => leaf
  | node _ l r, start =>
    node (!seen (start + (l.gates + r.gates)))
      (annotate seen l start) (annotate seen r (start + l.gates))

theorem annotate_gates (seen : Nat → Bool) (t : Tree) (start : Nat) :
    (annotate seen t start).gates = t.gates := by
  induction t generalizing start with
  | leaf => rfl
  | node b l r ihl ihr => simp only [annotate, gates, ihl, ihr]

private theorem sum_split (k m : Nat) (f : Nat → Nat) :
    sumN (k+m) f = sumN k f + sumN m (fun i => f (k+i)) := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => rw [← Nat.add_assoc, sumN, ih, sumN, Nat.add_assoc]

/-- Count the flag on the root too. The actual predicate `passes false`
    ignores that bit, as required, even when the root was never named. -/
theorem annotate_checks (seen : Nat → Bool) (t : Tree) (start : Nat) :
    (annotate seen t start).checks + (annotate seen t start).marked.toNat =
      sumN t.gates (fun i => (!seen (start+i)).toNat) := by
  induction t generalizing start with
  | leaf => rfl
  | node b l r ihl ihr =>
    rw [annotate, checks, marked, gates, sumN, sum_split]
    simp only [← Nat.add_assoc start l.gates]
    rw [← ihl start, ← ihr (start+l.gates)]
    omega

private theorem weighted_misses (seen : Nat → Bool) (p q k : Nat) :
    let c := sumN k fun i => (!seen i).toNat
    q ^ c * prodN k (fun i => weight p q (seen i)) = q ^ k * p ^ c := by
  induction k with
  | zero => simp [sumN, prodN]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [sumN, prodN, Nat.pow_add q, Nat.pow_succ q k, Nat.pow_add p,
      Nat.mul_mul_mul_comm, ih]
    cases h : seen k <;> simp [weight] <;> ac_rfl

/-- Any rational upper bound p/q for sqrt(104/125) can be used. -/
theorem rational_survival (t : Tree) (p q : Nat) (h : 104 * q^2 ≤ 125 * p^2) :
    q ^ t.checks * t.good ≤ p ^ t.checks * 5 ^ t.gates := by
  have hk := Nat.pow_le_pow_left h t.checks
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul q, ← Nat.pow_mul p,
    Nat.mul_comm 2 t.checks, Nat.pow_mul q, Nat.pow_mul p] at hk
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t.checks) (by decide : 0 < 125))
  calc
    _ = (q ^ t.checks)^2 * (125 ^ t.checks * t.good^2) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (q ^ t.checks)^2 * (104 ^ t.checks * (5 ^ t.gates)^2) := Nat.mul_le_mul_left _ t.survival
    _ = (104 ^ t.checks * (q ^ t.checks)^2) * (5 ^ t.gates)^2 := by ac_rfl
    _ ≤ (125 ^ t.checks * (p ^ t.checks)^2) * (5 ^ t.gates)^2 := Nat.mul_le_mul_right _ hk
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

private theorem with_root (t : Tree) (p q : Nat) (hpq : p ≤ q) (h : 104 * q^2 ≤ 125 * p^2) :
    let c := t.checks + t.marked.toNat
    p * q^c * t.good ≤ q * 5^t.gates * p^c := by
  have root : p * q ^ t.marked.toNat ≤ q * p ^ t.marked.toNat := by
    cases t.marked <;> simp [hpq, Nat.mul_comm]
  dsimp only
  rw [Nat.pow_add q, Nat.pow_add p]
  calc
    _ = (p * q ^ t.marked.toNat) * (q ^ t.checks * t.good) := by ac_rfl
    _ ≤ (q * p ^ t.marked.toNat) * (p ^ t.checks * 5 ^ t.gates) :=
      Nat.mul_le_mul root (t.rational_survival p q h)
    _ = _ := by ac_rfl

theorem per_word (t : Tree) (seen : Nat → Bool) (p q : Nat) (hq : 0 < q)
    (hpq : p ≤ q) (h : 104 * q^2 ≤ 125 * p^2) :
    p * q^t.gates * (annotate seen t 0).good ≤
      q * 5^t.gates * prodN t.gates (fun i => weight p q (seen i)) := by
  let c := sumN t.gates fun i => (!seen i).toNat
  have bound := with_root (annotate seen t 0) p q hpq h
  simp only [annotate_checks, Nat.zero_add, annotate_gates] at bound
  have hw := weighted_misses seen p q t.gates
  dsimp only at hw
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := c) hq)
  calc
    _ = q^t.gates * (p * q^c * (annotate seen t 0).good) := by ac_rfl
    _ ≤ q^t.gates * (q * 5^t.gates * p^c) := Nat.mul_le_mul_left _ bound
    _ = q * 5^t.gates * (q^t.gates * p^c) := by ac_rfl
    _ = _ := by unfold c; rw [← hw]; ac_rfl

/-- Single-shape ambient count, before output polarity or wire-order division.
    No graph-validity or minimality test has been included. -/
def descriptions (t : Tree) (n : Nat) : Nat :=
  draw n (fun seen => (annotate seen t 0).good) (t.gates+1) (fun _ => false)

/-- All reference words summed out. Relative to the unrestricted count
    `5^s * total n (s+1)` the factor is at most `(q/p) ((p+q)/(2q))^s`. -/
theorem description_bound (t : Tree) (n p q : Nat) (hn : 0 < n) (hq : 0 < q)
    (hpq : p ≤ q) (h : 104 * q^2 ≤ 125 * p^2) :
    p * (2*q)^t.gates * t.descriptions n ≤
      q * 5^t.gates * References.total n (t.gates+1) * (p+q)^t.gates := by
  have hw := draw_mono (fun seen => t.per_word seen p q hq hpq h) n (t.gates+1) (fun _ => false)
  rw [draw_mul, draw_mul] at hw
  rw [descriptions, Nat.mul_pow]
  calc
    _ = 2^t.gates * (p * q^t.gates * draw n (fun seen => (annotate seen t 0).good)
        (t.gates+1) (fun _ => false)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hw
    _ = q * 5^t.gates * (2^t.gates * draw n (fun seen => prodN t.gates
        fun i => weight p q (seen i)) (t.gates+1) (fun _ => false)) := by ac_rfl
    _ ≤ _ := by
      rw [Nat.mul_assoc (q * 5^t.gates)]
      exact Nat.mul_le_mul_left _ (weighted_words n t.gates p q hn hpq)

theorem numerical_bound (t : Tree) (n : Nat) (hn : 0 < n) :
    91214035 * 200000000^t.gates * t.descriptions n ≤
      100000000 * 5^t.gates * References.total n (t.gates+1) * 191214035^t.gates :=
  t.description_bound n 91214035 100000000 hn (by decide) (by decide) (by decide)

end SemanticCompression.Tree
