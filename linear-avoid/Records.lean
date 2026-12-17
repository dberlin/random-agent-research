module

public import HistoryOrder

@[expose] public section

namespace LinearAvoid
variable {n L : ℕ} {X : Type} [DecidableEq X] (m : Model n L X)

inductive Key (n : ℕ) (X : Type) where
  | push (d : Fin n) (x : X) (b : Bool) (bs : List Bool)
  | merge (d : Fin n) (p : Head n X) (t : ℕ) (x : X) (b : Bool)

def Valid (L : ℕ) : Key n X → Prop
  | .push _ _ _ bs => bs.length < L
  | .merge _ _ t _ _ => t < n

def output : Key n X → X × Bool
  | .push _ x b _ | .merge _ _ _ x b => (x,b)

def slot (d : Fin n) (p : Head n X) := (pop m d.val p).getD (p.2,p)

def pushWord (d : Fin n) (u : X × List Bool) :=
  history m (d.val+1) (stack m d.val (m.head.read u.2)) u.1

def mergeWord (d : Fin n) (p : Head n X) (u : X × List Bool) :=
  history m (d.val+1) ((d.val,m.word.read u.2) :: stack m d.val (slot m d p).2) u.1

def value : Key n X → List ℕ
  | .push d x b bs => score (pushWord m d (grow m.g (L-(bs.length+1)) x (b :: bs))) (bs.length+1)
  | .merge d p t x b =>
    let ys := m.word.pack (slot m d p).1
    score (mergeWord m d p (grow m.g t x (b :: ys.drop (t+1)))) (n-t)

def ready (d : Fin n) (p : Head n X) (x : X) : Key n X :=
  match pop m d.val p with
  | none => .push d x ((m.head.pack p).headD false) (m.head.pack p).tail
  | some (y,_) => .merge d p 0 x ((m.word.pack y).headD false)

def recover (k : Key n X) : Head n X × X :=
  match k with
  | .push _ x b bs => (m.head.read (b :: bs), x)
  | .merge _ p _ x _ => (p,x)

theorem restore (bs : List Bool) (h : 0 < bs.length) : bs.headD false :: bs.tail = bs := by
  cases bs with
  | nil => simp at h
  | cons => rfl

omit [DecidableEq X] in
theorem ready_recover (d : Fin n) (p : Head n X) (x : X) :
    recover m (ready m d p x) = (p,x) := by
  have hp : 0 < (m.head.pack p).length := by rw [m.head.size]; exact m.wide
  unfold ready
  split
  · simp only [recover, restore _ hp, m.head.round]
  · rfl

omit [DecidableEq X] in
theorem ready_valid (d : Fin n) (p : Head n X) (x : X) : Valid L (ready m d p x) := by
  unfold ready
  split
  · simp only [Valid, List.length_tail, m.head.size]; have := m.wide; omega
  · exact m.pos

theorem ready_value (d : Fin n) (p : Head n X) (x : X) :
    ∃ i, value m (ready m d p x) = score (history m (d.val+1) (stack m (d.val+1) p) x) i := by
  unfold ready
  cases h : pop m d.val p with
  | none =>
    have hp : 0 < (m.head.pack p).length := by rw [m.head.size]; exact m.wide
    refine ⟨L, ?_⟩
    have he : (m.head.pack p).tail.length + 1 = L := by
      rw [List.length_tail, m.head.size]; have := m.wide; omega
    simp only [value, he, Nat.sub_self, restore _ hp, grow, pushWord, m.head.round, stack, h]
  | some r =>
    obtain ⟨y,q⟩ := r
    have hy : 0 < (m.word.pack y).length := by rw [m.word.size]; exact m.pos
    refine ⟨n, ?_⟩
    simp only [value, slot, h, Option.getD_some, Nat.zero_add, List.drop_one, restore _ hy,
      grow, mergeWord, m.word.round, stack, Nat.sub_zero]

theorem pushed (d : Fin n) (z : X) :
    let s := stack m n (d.castSucc,z)
    let x := target m (marks s)
    ∀ i j, score (history m n s x) i < score (pushWord m d (grow m.g L z [])) j := by
  intro s x i j
  rw [show history m n s x = pushWord m d (grow m.g L z []) ++ [0,m.index x] by
    unfold history
    rw [Nat.sub_self, tree, ite_eq_left (show x = target m (marks s) from rfl)]
    change past m (stack m n (d.castSucc,z)) ++ _ = _
    rw [push_stack m d z n d.isLt, past]
    rfl]
  exact blue_before _ _ _ _

theorem merged (d : Fin n) (p : Head n X) (z : X) (i j : ℕ) :
    score (history m d.val (stack m d.val (slot m d p).2) z) i <
      score (mergeWord m d p (grow m.g n z [])) j := by
  let s := stack m d.val (slot m d p).2
  have he : history m d.val s z = mergeWord m d p (grow m.g n z []) ++ [0,m.index z] := by
    unfold mergeWord history
    rw [show n-d.val = n-(d.val+1)+1 by omega, tree,
      show n-(n-(d.val+1)+1) = d.val by omega]
    simp only [past, marks, List.map_cons, branch, s, List.append_assoc]
  rw [he]
  exact blue_before _ _ _ _

#print axioms ready_recover
#print axioms ready_valid
#print axioms ready_value
#print axioms pushed
#print axioms merged
end LinearAvoid
