import DescriptionCount

/-! An explicit `2s`-bit cover of ordered full binary tree shapes. The
    denominator-cleared estimate sums over every shape, reference word,
    passing label assignment and output polarity, before quotienting by
    the two orders of each predecessor pair. -/
namespace SemanticCompression.Tree

/-- Validate a postorder reference schedule. At entry, `done` gates and
    `start` leaves have been emitted. The right subtree sees every gate
    and leaf of the left subtree, but not the gate at their common parent. -/
def legalRefs (n : Nat) (word : Nat → Nat) : Tree → Nat → Nat → Prop
  | leaf, done, start => word start < n + done
  | node _ l r, done, start =>
    legalRefs n word l done start ∧ legalRefs n word r (done+l.gates) (start+l.gates+1)

theorem reference_alphabet (n : Nat) (word : Nat → Nat) (t : Tree) (done start : Nat)
    (hd : done ≤ start) (h : legalRefs n word t done start) :
    ∀ j, start ≤ j → j ≤ start+t.gates → word j < n+j := by
  induction t generalizing done start with
  | leaf =>
    rw [legalRefs] at h
    rw [gates]
    intro j hj hj'
    rw [show j = start by omega]
    omega
  | node b l r ihl ihr =>
    rw [legalRefs] at h
    rw [gates]
    intro j hj hj'
    by_cases left : j ≤ start+l.gates
    · exact ihl done start hd h.1 j hj left
    · exact ihr (done+l.gates) (start+l.gates+1) (by omega) h.2 j (by omega) (by omega)

theorem legal_word (n : Nat) (word : Nat → Nat) (t : Tree) (h : legalRefs n word t 0 0) :
    ∀ j, j ≤ t.gates → word j < n+j :=
  fun j hj => reference_alphabet n word t 0 0 (Nat.le_refl _) h j (Nat.zero_le _) (by omega)

/-- The check flags belong to the references, not to the shape. -/
def clear : Tree → Tree
  | leaf => leaf
  | node _ l r => node false l.clear r.clear

theorem clear_gates (t : Tree) : t.clear.gates = t.gates := by
  induction t <;> simp [gates, clear, *]

theorem annotate_clear (t : Tree) (seen : Nat → Bool) (start : Nat) :
    annotate seen t.clear start = annotate seen t start := by
  induction t generalizing start with
  | leaf => rfl
  | node b l r ihl ihr => simp only [clear, annotate, clear_gates, ihl, ihr]

theorem descriptions_clear (t : Tree) (n : Nat) : t.clear.descriptions n = t.descriptions n := by
  simp only [descriptions, clear_gates, annotate_clear]

/-- Preorder gate/leaf bits, omitting the last leaf bit (always false). -/
def code : Tree → List Bool
  | leaf => []
  | node _ l r => true :: (l.code ++ false :: r.code)

theorem code_length (t : Tree) : t.code.length = 2 * t.gates := by
  induction t with
  | leaf => rfl
  | node b l r ihl ihr =>
    simp only [code, List.length_cons, List.length_append, ihl, ihr, gates]
    omega

private def parse : Nat → List Bool → Option (Tree × List Bool)
  | 0, _ | _, [] => none
  | _+1, false :: rest => some (leaf, rest)
  | fuel+1, true :: rest => do
    let (l, rest) ← parse fuel rest
    let (r, rest) ← parse fuel rest
    return (node false l r, rest)

private theorem parse_code (t : Tree) (rest : List Bool) (fuel : Nat) (h : t.gates < fuel) :
    parse fuel (t.code ++ false :: rest) = some (t.clear, rest) := by
  induction t generalizing fuel rest with
  | leaf => cases fuel with
    | zero => omega
    | succ => rfl
  | node b l r ihl ihr =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [gates] at h
      simp [code, List.append_assoc, parse, ihl _ fuel (by omega), ihr _ fuel (by omega), clear]

/-- Malformed words and shapes of an unintended size contribute zero. -/
def decode (s : Nat) (w : List Bool) : Option Tree :=
  match parse (s+1) (w ++ [false]) with
  | some (t, []) => if t.gates = s then some t else none
  | _ => none

theorem decode_code (t : Tree) : decode t.gates t.code = some t.clear := by
  unfold decode
  rw [parse_code t [] _ (by omega)]
  simp [clear_gates]

/-- Different ordered shapes have different codes. -/
theorem code_injective {t u : Tree} (h : t.code = u.code) : t.clear = u.clear := by
  have len := congrArg List.length h
  rw [code_length, code_length] at len
  have ht := decode_code t
  rw [h, show t.gates = u.gates by omega, decode_code] at ht
  exact (Option.some.inj ht).symm

private theorem decode_size {s : Nat} {w : List Bool} {t : Tree}
    (h : decode s w = some t) : t.gates = s := by
  unfold decode at h
  split at h
  · split at h <;> simp_all
  · contradiction

/-- Sum once over each length-k binary word. -/
def bitSum : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | k+1, f => bitSum k (fun w => f (false :: w)) + bitSum k (fun w => f (true :: w))

private theorem bit_bound (k a b : Nat) (f : List Bool → Nat)
    (h : ∀ w, w.length = k → a * f w ≤ b) :
    a * bitSum k f ≤ 2 ^ k * b := by
  induction k generalizing f with
  | zero => simpa [bitSum] using h [] rfl
  | succ k ih =>
    have left := ih (fun w => f (false :: w)) (fun w hw => h _ (by simp [hw]))
    have right := ih (fun w => f (true :: w)) (fun w hw => h _ (by simp [hw]))
    rw [bitSum, Nat.mul_add, Nat.pow_succ, Nat.mul_right_comm _ 2 b]
    omega

def wordCount (n s : Nat) (w : List Bool) : Nat :=
  match decode s w with
  | none => 0
  | some t => t.descriptions n

theorem covers_shape (n : Nat) (t : Tree) :
    t.code.length = 2 * t.gates ∧ wordCount n t.gates t.code = t.descriptions n := by
  refine ⟨t.code_length, ?_⟩
  simp [wordCount, decode_code, descriptions_clear]

/-- The factor 2 is the output polarity. The two incoming wires are still
    ordered at each gate; this is not a count of graph isomorphism classes. -/
def ordered (n s : Nat) := 2 * bitSum (2*s) (wordCount n s)

theorem ordered_bound (n s p q : Nat) (hn : 0 < n) (hq : 0 < q)
    (hpq : p ≤ q) (h : 104 * q^2 ≤ 125 * p^2) :
    p * (2*q)^s * ordered n s ≤ 2 * q * 20^s * References.total n (s+1) * (p+q)^s := by
  have bound : ∀ w : List Bool, w.length = 2*s → p * (2*q)^s * wordCount n s w ≤
      q * 5^s * References.total n (s+1) * (p+q)^s := by
    intro w _
    unfold wordCount
    cases hd : decode s w with
    | none => simp
    | some t =>
      have ht := description_bound t n p q hn hq hpq h
      rw [decode_size hd] at ht
      exact ht
  have all := bit_bound (2*s) _ _ _ bound
  rw [Nat.pow_mul, show (2:Nat)^2 = 4 by decide] at all
  rw [ordered, Nat.mul_left_comm _ 2]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 all)
  exact Nat.le_of_eq (by rw [show (20:Nat) = 4*5 from rfl, Nat.mul_pow 4 5]; ac_rfl)

theorem ordered_numerical (n s : Nat) (hn : 0 < n) :
    91214035 * 200000000^s * ordered n s ≤
      200000000 * 20^s * References.total n (s+1) * 191214035^s :=
  ordered_bound n s 91214035 100000000 hn (by decide) (by decide) (by decide)

/-- Capacity in whole groups of `2^s` distinct ordered descriptions. This
    definition alone does not pack the graphs into such groups. -/
def groupCapacity (n s : Nat) := ordered n s / 2^s

theorem capacity_bound (n s : Nat) (hn : 0 < n) :
    91214035 * 200000000^s * groupCapacity n s ≤
      200000000 * 10^s * References.total n (s+1) * 191214035^s := by
  have packs : groupCapacity n s * 2^s ≤ ordered n s := Nat.div_mul_le_self _ _
  have h := Nat.le_trans (Nat.mul_le_mul_left _ packs) (ordered_numerical n s hn)
  rw [show (20:Nat) = 10*2 from rfl, Nat.mul_pow 10 2] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := s) (by decide : 0 < 2))
  rw [Nat.mul_assoc (91214035 * 200000000^s)]
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

end SemanticCompression.Tree
