module

public import SolverModels
public import HistoryBound

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

/-! ## Generic Rose Trees and Preorder Flattening to `Tree m` -/

/-- A nonempty ordered rose tree with node payloads of type `α`. -/
inductive RoseTree (α : Type) where
  | node (val : α) (children : List (RoseTree α))

namespace RoseTree
variable {α : Type}

def val : RoseTree α → α
  | .node a _ => a

def children : RoseTree α → List (RoseTree α)
  | .node _ cs => cs

def size : RoseTree α → ℕ
  | .node _ cs => 1 + (cs.attach.map fun ⟨c, _⟩ => c.size).sum

def sizeList (cs : List (RoseTree α)) : ℕ :=
  (cs.map size).sum

theorem size_node (a : α) (cs : List (RoseTree α)) :
    (RoseTree.node a cs).size = 1 + sizeList cs := by
  simp [size, sizeList]

theorem size_pos (t : RoseTree α) : 1 ≤ t.size := by
  cases t with
  | node a cs => rw [size_node]; omega

theorem sizeList_nil : sizeList ([] : List (RoseTree α)) = 0 := rfl

theorem sizeList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    sizeList (c :: cs) = c.size + sizeList cs := by
  simp [sizeList]

theorem sizeList_append (cs₁ cs₂ : List (RoseTree α)) :
    sizeList (cs₁ ++ cs₂) = sizeList cs₁ + sizeList cs₂ := by
  simp [sizeList, List.map_append, List.sum_append]

def preorder : RoseTree α → List α
  | .node a cs => a :: (cs.attach.map fun ⟨c, _⟩ => c.preorder).flatten

def preorderList (cs : List (RoseTree α)) : List α :=
  (cs.map preorder).flatten

theorem preorder_node (a : α) (cs : List (RoseTree α)) :
    (RoseTree.node a cs).preorder = a :: preorderList cs := by
  simp [preorder, preorderList]

theorem preorderList_nil : preorderList ([] : List (RoseTree α)) = [] := rfl

theorem preorderList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    preorderList (c :: cs) = c.preorder ++ preorderList cs := by
  simp [preorderList]

theorem preorderList_append (cs₁ cs₂ : List (RoseTree α)) :
    preorderList (cs₁ ++ cs₂) = preorderList cs₁ ++ preorderList cs₂ := by
  simp [preorderList, List.map_append, List.flatten_append]

mutual
theorem length_preorder (t : RoseTree α) : t.preorder.length = t.size := by
  match t with
  | .node a cs =>
    rw [preorder_node, size_node, List.length_cons, length_preorderList cs]
    omega

theorem length_preorderList : ∀ cs : List (RoseTree α), (preorderList cs).length = sizeList cs
  | [] => rfl
  | c :: cs => by
    rw [preorderList_cons, sizeList_cons, List.length_append, length_preorder c,
      length_preorderList cs]
end

mutual
/-- Parent indices for the non-root vertices of `t` placed at preorder index `base`. -/
def parentList (t : RoseTree α) (base : ℕ) : List ℕ :=
  match t with
  | .node _ cs => parentListForest base (base + 1) cs

/-- Parent indices for a forest `cs` whose roots are children of `p`, placed starting at `off`. -/
def parentListForest (p off : ℕ) : List (RoseTree α) → List ℕ
  | [] => []
  | c :: cs => p :: (parentList c off ++ parentListForest p (off + c.size) cs)
end

mutual
theorem length_parentList (t : RoseTree α) (base : ℕ) :
    (parentList t base).length = t.size - 1 := by
  match t with
  | .node a cs =>
    simp only [parentList, size_node, Nat.add_sub_cancel_left]
    exact length_parentListForest base (base + 1) cs

theorem length_parentListForest (p off : ℕ) :
    ∀ cs : List (RoseTree α), (parentListForest p off cs).length = sizeList cs
  | [] => rfl
  | c :: cs => by
    simp only [parentListForest, sizeList_cons, List.length_cons, List.length_append]
    have h1 := length_parentList c off
    have h2 := length_parentListForest p (off + c.size) cs
    have hp := c.size_pos
    omega
end

mutual
theorem parentList_bounds (t : RoseTree α) (base : ℕ) :
    (∀ x ∈ parentList t base, base ≤ x ∧ x < base + t.size) ∧
    (∀ i (hi : i < (parentList t base).length), (parentList t base)[i] < base + i + 1) := by
  match t with
  | .node a cs =>
    simp only [parentList, size_node]
    have hf := parentListForest_bounds base (base + 1) (Nat.lt_succ_self base) cs
    refine ⟨fun x hx => ?_, fun i hi => ?_⟩
    · rcases hf.1 x hx with rfl | ⟨hlo, hhi⟩
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩
    · have h := hf.2 i hi
      omega

theorem parentListForest_bounds (p off : ℕ) (hpo : p < off) :
    ∀ cs : List (RoseTree α),
      (∀ x ∈ parentListForest p off cs, x = p ∨ (off ≤ x ∧ x < off + sizeList cs)) ∧
      (∀ i (hi : i < (parentListForest p off cs).length),
        (parentListForest p off cs)[i] < off + i)
  | [] => ⟨fun _ h => (by cases h), fun _ hi => (by simp [parentListForest] at hi)⟩
  | c :: cs => by
    have hc := parentList_bounds c off
    have hcs := parentListForest_bounds p (off + c.size) (by have := c.size_pos; omega) cs
    have hlc := length_parentList c off
    have hpos := c.size_pos
    refine ⟨fun x hx => ?_, fun i hi => ?_⟩
    · simp only [parentListForest, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · obtain ⟨h1, h2⟩ := hc.1 x hx
        exact Or.inr ⟨h1, by rw [sizeList_cons]; omega⟩
      · rcases hcs.1 x hx with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, by rw [sizeList_cons]; omega⟩
    · cases i with
      | zero =>
        simp only [parentListForest, List.getElem_cons_zero]
        omega
      | succ i =>
        simp only [parentListForest, List.getElem_cons_succ]
        by_cases hlt : i < (parentList c off).length
        · rw [List.getElem_append_left hlt]
          have := hc.2 i hlt
          omega
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          have hlt' : i - (parentList c off).length < (parentListForest p (off + c.size) cs).length := by
            simp only [parentListForest, List.length_cons, List.length_append] at hi
            omega
          have := hcs.2 (i - (parentList c off).length) hlt'
          omega
end

/-- `Subtree sub t` holds when `sub` is a subtree of `t` (possibly `t` itself). -/
inductive Subtree : RoseTree α → RoseTree α → Prop where
  | refl (t : RoseTree α) : Subtree t t
  | child {sub c : RoseTree α} {a : α} {cs : List (RoseTree α)} :
      c ∈ cs → Subtree sub c → Subtree sub (.node a cs)

/-- `ProperSubtree sub t` holds when `sub` is a strict descendant of `t`. -/
def ProperSubtree (sub t : RoseTree α) : Prop :=
  ∃ c ∈ t.children, Subtree sub c

theorem ProperSubtree.toSubtree {sub t : RoseTree α} (h : ProperSubtree sub t) : Subtree sub t := by
  cases t with
  | node a cs =>
    obtain ⟨c, hc, hsub⟩ := h
    exact .child hc hsub

theorem Subtree.mem_preorder {sub t : RoseTree α} (h : Subtree sub t) :
    sub.val ∈ t.preorder := by
  induction h with
  | refl =>
    cases sub with
    | node a cs => simp [preorder_node, val]
  | child hc _ ih =>
    rw [preorder_node]
    refine List.mem_cons_of_mem _ ?_
    simp only [preorderList, List.mem_flatten, List.mem_map]
    exact ⟨_, ⟨_, hc, rfl⟩, ih⟩

private theorem list_filter_range_eq_nil {n : ℕ} {p : ℕ → Bool} (h : ∀ i < n, p i = false) :
    (List.range n).filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro i hi
  simp only [List.mem_range] at hi
  simp [h i hi]

private theorem list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

private theorem filter_range_split (n₁ n₂ : ℕ) (p : ℕ → Bool) (f : ℕ → α) :
    ((List.range (n₁ + n₂)).filter p).map f =
      ((List.range n₁).filter p).map f ++
      ((List.range n₂).filter (fun j => p (n₁ + j))).map (fun j => f (n₁ + j)) := by
  rw [list_range_add, List.filter_append, List.map_append, List.filter_map, List.map_map]
  rfl

private theorem getElem!_append_left [Inhabited α] {l₁ l₂ : List α} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂)[i]! = l₁[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left hi]

private theorem getElem!_append_right [Inhabited α] {l₁ l₂ : List α} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂)[i]! = l₂[i - l₁.length]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right hi]

private theorem forest_children_at_parent [Inhabited α] (p off : ℕ) (hpo : p < off)
    (cs : List (RoseTree α)) :
    ((List.range (parentListForest p off cs).length).filter fun i =>
        decide ((parentListForest p off cs)[i]! = p)).map
      (fun i => (preorderList cs)[i]!) = cs.map RoseTree.val := by
  induction cs generalizing off with
  | nil => simp [parentListForest]
  | cons c cs ih =>
    have hlc := length_parentList c off
    have hlcs := length_parentListForest p (off + c.size) cs
    have hlp := length_preorder c
    have hpos := c.size_pos
    have hlen : (parentListForest p off (c :: cs)).length =
        1 + ((parentList c off).length + (parentListForest p (off + c.size) cs).length) := by
      simp [parentListForest]; omega
    rw [hlen]
    rw [filter_range_split 1]
    have h0 : ((List.range 1).filter fun i =>
        decide ((parentListForest p off (c :: cs))[i]! = p)).map
        (fun i => (preorderList (c :: cs))[i]!) = [c.val] := by
      cases c with
      | node a gcs =>
        simp [List.range_succ, parentListForest, preorderList, preorder_node, RoseTree.val]
    rw [h0]
    rw [filter_range_split (parentList c off).length]
    have hmid : ((List.range (parentList c off).length).filter fun j =>
        decide ((parentListForest p off (c :: cs))[1 + j]! = p)) = [] := by
      apply list_filter_range_eq_nil
      intro j hj
      have hge : off ≤ (parentList c off)[j] :=
        ((parentList_bounds c off).1 _ (List.getElem_mem hj)).1
      have heq : (parentListForest p off (c :: cs))[1 + j]! = (parentList c off)[j] := by
        simp only [parentListForest, Nat.one_add, List.getElem!_cons_succ]
        rw [getElem!_append_left hj, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rfl
      rw [heq]
      exact decide_eq_false (by omega)
    rw [hmid, List.map_nil, List.nil_append]
    have htail :
        ((List.range (parentListForest p (off + c.size) cs).length).filter fun j =>
            decide ((parentListForest p off (c :: cs))[1 + ((parentList c off).length + j)]! = p)).map
          (fun j => (preorderList (c :: cs))[1 + ((parentList c off).length + j)]!) =
        ((List.range (parentListForest p (off + c.size) cs).length).filter fun j =>
            decide ((parentListForest p (off + c.size) cs)[j]! = p)).map
          (fun j => (preorderList cs)[j]!) := by
      have hf1 : (fun j => decide ((parentListForest p off (c :: cs))[1 + ((parentList c off).length + j)]! = p)) =
          (fun j => decide ((parentListForest p (off + c.size) cs)[j]! = p)) := by
        funext j
        have heq : (parentListForest p off (c :: cs))[1 + ((parentList c off).length + j)]! =
            (parentListForest p (off + c.size) cs)[j]! := by
          simp only [parentListForest, Nat.one_add, List.getElem!_cons_succ]
          rw [getElem!_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rw [heq]
      have hf2 : (fun j => (preorderList (c :: cs))[1 + ((parentList c off).length + j)]!) =
          (fun j => (preorderList cs)[j]!) := by
        funext j
        rw [preorderList_cons, getElem!_append_right (by omega)]
        congr 1; omega
      rw [hf1, hf2]
    rw [htail, ih (off + c.size) (by omega)]
    rfl

mutual
theorem parentList_spec [Inhabited α] (t : RoseTree α) (base : ℕ) :
    ∀ k, k < t.size →
      ∃ sub : RoseTree α,
        (k = 0 → sub = t) ∧ (0 < k → ProperSubtree sub t) ∧
        t.preorder[k]! = sub.val ∧
        ((List.range (parentList t base).length).filter fun i =>
            decide ((parentList t base)[i]! = base + k)).map
          (fun i => t.preorder[i + 1]!) = sub.children.map RoseTree.val := by
  match t with
  | .node a cs =>
    intro k hk
    cases k with
    | zero =>
      refine ⟨.node a cs, fun _ => rfl, fun h => by omega, ?_, ?_⟩
      · simp [preorder_node, RoseTree.val]
      · simp only [Nat.add_zero, parentList, preorder_node, List.getElem!_cons_succ]
        exact forest_children_at_parent base (base + 1) (Nat.lt_succ_self base) cs
    | succ k' =>
      rw [size_node] at hk
      have hk' : k' < sizeList cs := by omega
      obtain ⟨sub, hsub_mem, hval, hch⟩ :=
        parentListForest_spec base (base + 1) (Nat.lt_succ_self base) cs k' hk'
      refine ⟨sub, fun h => by omega, fun _ => hsub_mem, ?_, ?_⟩
      · simp only [preorder_node, List.getElem!_cons_succ]
        exact hval
      · simp only [parentList, preorder_node, List.getElem!_cons_succ]
        have heq : base + (k' + 1) = (base + 1) + k' := by omega
        rw [heq]
        exact hch

theorem parentListForest_spec [Inhabited α] (p off : ℕ) (hpo : p < off) :
    ∀ (cs : List (RoseTree α)) (k : ℕ), k < sizeList cs →
      ∃ sub : RoseTree α,
        (∃ c ∈ cs, Subtree sub c) ∧
        (preorderList cs)[k]! = sub.val ∧
        ((List.range (parentListForest p off cs).length).filter fun i =>
            decide ((parentListForest p off cs)[i]! = off + k)).map
          (fun i => (preorderList cs)[i]!) = sub.children.map RoseTree.val
  | [], _, hk => by simp [sizeList] at hk
  | c :: cs, k, hk => by
    have hlc := length_parentList c off
    have hlcs := length_parentListForest p (off + c.size) cs
    have hlp := length_preorder c
    have hpos := c.size_pos
    have hlen : (parentListForest p off (c :: cs)).length =
        1 + ((parentList c off).length + (parentListForest p (off + c.size) cs).length) := by
      simp [parentListForest]; omega
    by_cases hkc : k < c.size
    · obtain ⟨sub, h0, hgt, hval, hch⟩ := parentList_spec c off k hkc
      have hsub_c : Subtree sub c := by
        cases k with
        | zero => rw [h0 rfl]; exact .refl c
        | succ _ => exact (hgt (Nat.succ_pos _)).toSubtree
      refine ⟨sub, ⟨c, List.mem_cons_self .., hsub_c⟩, ?_, ?_⟩
      · rw [preorderList_cons, getElem!_append_left (by omega)]
        exact hval
      · rw [hlen, filter_range_split 1]
        have hhead : ((List.range 1).filter fun i =>
            decide ((parentListForest p off (c :: cs))[i]! = off + k)) = [] := by
          apply list_filter_range_eq_nil
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [parentListForest, List.getElem!_cons_zero]
          exact decide_eq_false (by omega)
        rw [hhead, List.map_nil, List.nil_append, filter_range_split (parentList c off).length]
        have hright : ((List.range (parentListForest p (off + c.size) cs).length).filter fun j =>
            decide ((parentListForest p off (c :: cs))[1 + ((parentList c off).length + j)]! = off + k)) = [] := by
          apply list_filter_range_eq_nil
          intro j hj
          have heq : (parentListForest p off (c :: cs))[1 + ((parentList c off).length + j)]! =
              (parentListForest p (off + c.size) cs)[j] := by
            simp only [parentListForest, Nat.one_add, List.getElem!_cons_succ]
            rw [getElem!_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rfl
          rw [heq]
          rcases (parentListForest_bounds p (off + c.size) (by omega) cs).1 _ (List.getElem_mem hj) with h | ⟨h1, _⟩
          · exact decide_eq_false (by omega)
          · exact decide_eq_false (by omega)
        rw [hright, List.map_nil, List.append_nil]
        have hmid_eq :
            ((List.range (parentList c off).length).filter fun j =>
                decide ((parentListForest p off (c :: cs))[1 + j]! = off + k)).map
              (fun j => (preorderList (c :: cs))[1 + j]!) =
            ((List.range (parentList c off).length).filter fun j =>
                decide ((parentList c off)[j]! = off + k)).map
              (fun j => c.preorder[j + 1]!) := by
          have hf1 : ∀ j ∈ List.range (parentList c off).length,
              decide ((parentListForest p off (c :: cs))[1 + j]! = off + k) =
              decide ((parentList c off)[j]! = off + k) := by
            intro j hj
            simp only [List.mem_range] at hj
            simp only [parentListForest, Nat.one_add, List.getElem!_cons_succ]
            rw [getElem!_append_left hj]
          rw [List.filter_congr hf1]
          apply List.map_congr_left
          intro j hj
          have hj' : j < (parentList c off).length := List.mem_range.mp (List.mem_of_mem_filter hj)
          rw [preorderList_cons, getElem!_append_left (by omega)]
          congr 1; omega
        rw [hmid_eq]
        exact hch
    · have hkcs : k - c.size < sizeList cs := by rw [sizeList_cons] at hk; omega
      obtain ⟨sub, ⟨c', hc', hsub_c'⟩, hval, hch⟩ :=
        parentListForest_spec p (off + c.size) (by omega) cs (k - c.size) hkcs
      refine ⟨sub, ⟨c', List.mem_cons_of_mem _ hc', hsub_c'⟩, ?_, ?_⟩
      · rw [preorderList_cons, getElem!_append_right (by omega), hlp]
        exact hval
      · rw [hlen, filter_range_split 1]
        have hhead : ((List.range 1).filter fun i =>
            decide ((parentListForest p off (c :: cs))[i]! = off + k)) = [] := by
          apply list_filter_range_eq_nil
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [parentListForest, List.getElem!_cons_zero]
          exact decide_eq_false (by omega)
        rw [hhead, List.map_nil, List.nil_append, filter_range_split (parentList c off).length]
        have hmid : ((List.range (parentList c off).length).filter fun j =>
            decide ((parentListForest p off (c :: cs))[1 + j]! = off + k)) = [] := by
          apply list_filter_range_eq_nil
          intro j hj
          have hlt : (parentList c off)[j] < off + c.size :=
            ((parentList_bounds c off).1 _ (List.getElem_mem hj)).2
          have heq : (parentListForest p off (c :: cs))[1 + j]! = (parentList c off)[j] := by
            simp only [parentListForest, Nat.one_add, List.getElem!_cons_succ]
            rw [getElem!_append_left hj, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rfl
          rw [heq]
          exact decide_eq_false (by omega)
        rw [hmid, List.map_nil, List.nil_append]
        have hright_eq :
            ((List.range (parentListForest p (off + c.size) cs).length).filter fun j =>
                decide ((parentListForest p off (c :: cs))[1 + ((parentList c off).length + j)]! = off + k)).map
              (fun j => (preorderList (c :: cs))[1 + ((parentList c off).length + j)]!) =
            ((List.range (parentListForest p (off + c.size) cs).length).filter fun j =>
                decide ((parentListForest p (off + c.size) cs)[j]! = (off + c.size) + (k - c.size))).map
              (fun j => (preorderList cs)[j]!) := by
          have hoff : off + k = (off + c.size) + (k - c.size) := by omega
          have hf1 : (fun j => decide ((parentListForest p off (c :: cs))[1 + ((parentList c off).length + j)]! = off + k)) =
              (fun j => decide ((parentListForest p (off + c.size) cs)[j]! = (off + c.size) + (k - c.size))) := by
            funext j
            simp only [parentListForest, Nat.one_add, List.getElem!_cons_succ]
            rw [getElem!_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hoff]
          have hf2 : (fun j => (preorderList (c :: cs))[1 + ((parentList c off).length + j)]!) =
              (fun j => (preorderList cs)[j]!) := by
            funext j
            rw [preorderList_cons, getElem!_append_right (by omega)]
            congr 1; omega
          rw [hf1, hf2]
        rw [hright_eq]
        exact hch
end

/-- Flatten a rose tree of size `m + 1` into a preorder `Tree m` and vertex labeling `Fin (m + 1) → α`. -/
def toTree {m : ℕ} (t : RoseTree α) (hsize : t.size = m + 1) : Tree m where
  parent e := ⟨(parentList t 0)[e.val]'(by rw [length_parentList, hsize]; exact e.isLt),
    by
      have h := (parentList_bounds t 0).2 e.val (by rw [length_parentList, hsize]; exact e.isLt)
      omega⟩
  earlier e := by
    show (parentList t 0)[e.val]'(by rw [length_parentList, hsize]; exact e.isLt) < e.val + 1
    have h := (parentList_bounds t 0).2 e.val (by rw [length_parentList, hsize]; exact e.isLt)
    omega

def toFun {m : ℕ} (t : RoseTree α) (hsize : t.size = m + 1) (v : Fin (m + 1)) : α :=
  t.preorder[v.val]'(by rw [length_preorder, hsize]; exact v.isLt)

theorem ofFn_toFun {m : ℕ} (t : RoseTree α) (hsize : t.size = m + 1) :
    List.ofFn (t.toFun hsize) = t.preorder := by
  apply List.ext_getElem
  · simp [length_preorder, hsize]
  · intro i hi₁ hi₂
    rw [List.getElem_ofFn]
    rfl

theorem toFun_zero {m : ℕ} (t : RoseTree α) (hsize : t.size = m + 1) :
    t.toFun hsize 0 = t.val := by
  cases t with
  | node a cs => simp [toFun, preorder_node, RoseTree.val]

private theorem finRange_filter_map {m : ℕ} (p : Fin m → Bool) (f : Fin m → α) (d : α) :
    ((List.finRange m).filter p).map f =
      ((List.range m).filter (fun i => if h : i < m then p ⟨i, h⟩ else false)).map
        (fun i => if h : i < m then f ⟨i, h⟩ else d) := by
  have haux : ∀ k (hk : k ≤ m),
      (((List.range k).pmap (fun i hi => (⟨i, Nat.lt_of_lt_of_le hi hk⟩ : Fin m))
        (fun _ hi => List.mem_range.mp hi)).filter p).map f =
      ((List.range k).filter (fun i => if h : i < m then p ⟨i, h⟩ else false)).map
        (fun i => if h : i < m then f ⟨i, h⟩ else d) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkm : k < m := hk
      have hpmap_succ :
          (List.range (k + 1)).pmap (fun i hi => (⟨i, Nat.lt_of_lt_of_le hi hk⟩ : Fin m))
            (fun _ hi => List.mem_range.mp hi) =
          (List.range k).pmap (fun i hi => (⟨i, Nat.lt_of_lt_of_le hi (Nat.le_of_succ_le hk)⟩ : Fin m))
            (fun _ hi => List.mem_range.mp hi) ++ [⟨k, hkm⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          by_cases hik : i < k
          · simp [List.getElem_append_left, hik]
          · have hik' : i = k := by simp at hi₁; omega
            subst hik'
            simp [List.getElem_append_right]
      rw [hpmap_succ, List.filter_append, List.map_append, List.range_succ,
        List.filter_append, List.map_append, ih (Nat.le_of_succ_le hk)]
      congr 1
      simp only [List.filter_cons, List.filter_nil, dite_eq_left hkm]
      split_ifs <;> simp [hkm]
  have hfr : List.finRange m =
      (List.range m).pmap (fun i hi => (⟨i, hi⟩ : Fin m)) (fun _ hi => List.mem_range.mp hi) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  rw [hfr]
  exact haux m le_rfl

/-- Preorder flattening preserves the exact ordered child list at every vertex. -/
theorem toTree_spec {m : ℕ} (t : RoseTree α) (hsize : t.size = m + 1) (v : Fin (m + 1)) :
    ∃ sub : RoseTree α,
      (v = 0 → sub = t) ∧ (v ≠ 0 → ProperSubtree sub t) ∧
      t.toFun hsize v = sub.val ∧
      (DNNF.childEdges (t.toTree hsize) v).map (fun e => t.toFun hsize e.succ) =
        sub.children.map RoseTree.val := by
  let _ : Inhabited α := ⟨t.val⟩
  obtain ⟨sub, h0, hgt, hval, hch⟩ := parentList_spec t 0 v.val (by omega)
  refine ⟨sub, fun hv => h0 (by simp [hv]), fun hv => hgt (Nat.pos_of_ne_zero (fun h => hv (Fin.ext h))), ?_, ?_⟩
  · rw [← hval]
    unfold toFun
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_preorder, hsize]; exact v.isLt)]
    rfl
  · rw [← hch]
    have hlen : (parentList t 0).length = m := by rw [length_parentList, hsize]; simp
    rw [hlen]
    simp only [DNNF.childEdges, Nat.zero_add]
    rw [finRange_filter_map _ _ t.val]
    have hfilt :
        (List.range m).filter (fun i =>
          if h : i < m then decide ((t.toTree hsize).parent ⟨i, h⟩ = v) else false) =
        (List.range m).filter (fun i => decide ((parentList t 0)[i]! = v.val)) := by
      apply List.filter_congr
      intro i hi
      have him : i < m := List.mem_range.mp hi
      simp only [dite_eq_left him, toTree, Fin.ext_iff]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hfilt]
    apply List.map_congr_left
    intro i hi
    have him : i < m := List.mem_range.mp (List.mem_of_mem_filter hi)
    simp only [dite_eq_left him, toFun]
    rw [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_preorder, hsize]; omega)]
    rfl

end RoseTree

/-! ## Binary-AND DNNF Proof-Tree Fragment Cutting -/

namespace DNNF
variable {Gate X : Type}

/-- A DNNF has binary AND gates if every AND gate has at most two children. -/
def IsBinaryAnd (C : DNNF Gate X) : Prop :=
  ∀ g cs, C.kind g = .andGate cs → cs.length ≤ 2

theorem ProofFrag.litVars_hole {C : DNNF Gate X} (g : Gate) :
    (ProofFrag.hole (C := C) g).litVars = ∅ := by
  simp [ProofFrag.litVars, ProofFrag.lits]

theorem ProofFrag.litVars_constTrue {C : DNNF Gate X} (g : Gate) (hk : C.kind g = .const true) :
    (ProofFrag.constTrue g hk).litVars = ∅ := by
  simp [ProofFrag.litVars, ProofFrag.lits]

theorem ProofFrag.litVars_lit {C : DNNF Gate X} (g : Gate) (x : X) (b : Bool)
    (hk : C.kind g = .lit x b) :
    (ProofFrag.lit g x b hk).litVars = {x} := by
  simp [ProofFrag.litVars, ProofFrag.lits]

theorem ProofFrag.litVars_orStep {C : DNNF Gate X} {g c : Gate} {hs : List Gate}
    (cs : List Gate) (hk : C.kind g = .orGate cs) (hmem : c ∈ cs) (sub : ProofFrag C c hs) :
    (ProofFrag.orStep cs hk hmem sub).litVars = sub.litVars := rfl

theorem ProofFrag.litVars_andStep_nil {C : DNNF Gate X} {g : Gate} (hk : C.kind g = .andGate []) :
    (ProofFrag.andStep hk .nil).litVars = ∅ := by
  simp [ProofFrag.litVars, ProofFrag.lits, ProofFragList.lits]

theorem ProofFrag.litVars_andStep_one {C : DNNF Gate X} {g c : Gate} {hs : List Gate}
    (hk : C.kind g = .andGate [c]) (f : ProofFrag C c hs) :
    (ProofFrag.andStep hk (.cons f .nil)).litVars = f.litVars := by
  simp [ProofFrag.litVars, ProofFrag.lits, ProofFragList.lits]

theorem ProofFrag.litVars_andStep_two {C : DNNF Gate X} {g c₁ c₂ : Gate} {hs₁ hs₂ : List Gate}
    (hk : C.kind g = .andGate [c₁, c₂]) (f₁ : ProofFrag C c₁ hs₁) (f₂ : ProofFrag C c₂ hs₂) :
    (ProofFrag.andStep hk (.cons f₁ (.cons f₂ .nil))).litVars = f₁.litVars ∪ f₂.litVars := by
  simp [ProofFrag.litVars, ProofFrag.lits, ProofFragList.lits, image_union]

theorem ProofFrag.andStep_two_disjoint {C : DNNF Gate X} {g c₁ c₂ : Gate} {hs₁ hs₂ : List Gate}
    (hk : C.kind g = .andGate [c₁, c₂]) (f₁ : ProofFrag C c₁ hs₁) (f₂ : ProofFrag C c₂ hs₂) :
    Disjoint f₁.litVars f₂.litVars := by
  have hpw := C.decomp g [c₁, c₂] hk
  have hd : Disjoint (C.support c₁) (C.support c₂) :=
    (List.pairwise_cons.mp hpw).1 c₂ (List.mem_singleton_self c₂)
  exact hd.mono f₁.litVars_subset_support f₂.litVars_subset_support

theorem ProofFrag.litVars_andStep_two_card {C : DNNF Gate X} {g c₁ c₂ : Gate} {hs₁ hs₂ : List Gate}
    (hk : C.kind g = .andGate [c₁, c₂]) (f₁ : ProofFrag C c₁ hs₁) (f₂ : ProofFrag C c₂ hs₂) :
    (ProofFrag.andStep hk (.cons f₁ (.cons f₂ .nil))).litVars.card =
      f₁.litVars.card + f₂.litVars.card := by
  rw [ProofFrag.litVars_andStep_two, card_union_of_disjoint (ProofFrag.andStep_two_disjoint hk f₁ f₂)]

/-! ### Substituting a fragment into the first hole of another fragment -/

mutual
/-- Substitute `G` into the first open hole `h₀` of `F`. -/
def ProofFrag.plugFirst {C : DNNF Gate X} {g h₀ : Gate} {hs hs_rest ghs : List Gate} :
    ProofFrag C g hs → hs = h₀ :: hs_rest → ProofFrag C h₀ ghs →
    ProofFrag C g (ghs ++ hs_rest)
  | .hole g, heq, G =>
    have hg : g = h₀ := (List.cons.inj heq).1
    have hnil : hs_rest = [] := (List.cons.inj heq).2.symm
    (by subst hg; subst hnil; exact (List.append_nil ghs).symm ▸ G)
  | .constTrue _ _, heq, _ => nomatch heq
  | .lit _ _ _ _, heq, _ => nomatch heq
  | .orStep cs hk hmem sub, heq, G => .orStep cs hk hmem (sub.plugFirst heq G)
  | .andStep hk subs, heq, G =>
    let res := subs.plugFirst heq G
    res.2.2 ▸ .andStep hk res.2.1

def ProofFragList.plugFirst {C : DNNF Gate X} {h₀ : Gate} {cs : List Gate}
    {hss : List (List Gate)} {hs_rest ghs : List Gate} :
    ProofFragList C cs hss → hss.flatten = h₀ :: hs_rest → ProofFrag C h₀ ghs →
    Σ hss' : List (List Gate), PProd (ProofFragList C cs hss') (hss'.flatten = ghs ++ hs_rest)
  | .nil, heq, _ => nomatch heq
  | .cons (hs := []) f fs, heq, G =>
    have heq' : _ = h₀ :: hs_rest := by simpa using heq
    let res := fs.plugFirst heq' G
    ⟨[] :: res.1, ⟨.cons f res.2.1, by simp [res.2.2]⟩⟩
  | .cons (hs := h₁ :: hs₁') (hss := hss₂) f fs, heq, G =>
    have h1 : h₁ = h₀ := by
      simp only [List.flatten_cons, List.cons_append] at heq
      exact (List.cons.inj heq).1
    have h2 : hs₁' ++ hss₂.flatten = hs_rest := by
      simp only [List.flatten_cons, List.cons_append] at heq
      exact (List.cons.inj heq).2
    ⟨(ghs ++ hs₁') :: hss₂,
      ⟨.cons (f.plugFirst (by rw [h1]) G) fs,
        by simp [List.flatten_cons, List.append_assoc, h2]⟩⟩
end

private theorem ProofFrag.lits_cast {C : DNNF Gate X} {g : Gate} {hs₁ hs₂ : List Gate}
    (h : hs₁ = hs₂) (F : ProofFrag C g hs₁) :
    (h ▸ F : ProofFrag C g hs₂).lits = F.lits := by
  subst h; rfl

mutual
theorem ProofFrag.plugFirst_lits {C : DNNF Gate X} {g h₀ : Gate} {hs hs_rest ghs : List Gate} :
    (F : ProofFrag C g hs) → (heq : hs = h₀ :: hs_rest) → (G : ProofFrag C h₀ ghs) →
    (F.plugFirst heq G).lits = F.lits ∪ G.lits
  | .hole g, heq, G => by
    have hg : g = h₀ := (List.cons.inj heq).1
    have hnil : hs_rest = [] := (List.cons.inj heq).2.symm
    subst hg; subst hnil
    simp only [ProofFrag.plugFirst, ProofFrag.lits, empty_union]
    exact ProofFrag.lits_cast (List.append_nil ghs).symm G
  | .constTrue _ _, heq, _ => nomatch heq
  | .lit _ _ _ _, heq, _ => nomatch heq
  | .orStep cs hk hmem sub, heq, G =>
    sub.plugFirst_lits heq G
  | .andStep hk subs, heq, G => by
    simp only [ProofFrag.plugFirst]
    rw [ProofFrag.lits_cast]
    exact subs.plugFirst_lits heq G

theorem ProofFragList.plugFirst_lits {C : DNNF Gate X} {h₀ : Gate} {cs : List Gate}
    {hss : List (List Gate)} {hs_rest ghs : List Gate} :
    (Fs : ProofFragList C cs hss) → (heq : hss.flatten = h₀ :: hs_rest) → (G : ProofFrag C h₀ ghs) →
    (Fs.plugFirst heq G).2.1.lits = Fs.lits ∪ G.lits
  | .nil, heq, _ => nomatch heq
  | .cons (hs := []) f fs, heq, G => by
    simp only [ProofFragList.plugFirst, ProofFragList.lits]
    rw [fs.plugFirst_lits (by simpa using heq) G, union_assoc]
  | .cons (hs := h₁ :: hs₁') f fs, heq, G => by
    simp only [ProofFragList.plugFirst, ProofFragList.lits]
    rw [f.plugFirst_lits _ G]
    ext p; simp [or_left_comm, or_comm]
end

theorem ProofFrag.plugFirst_litVars {C : DNNF Gate X} {g h₀ : Gate} {hs hs_rest ghs : List Gate}
    (F : ProofFrag C g hs) (heq : hs = h₀ :: hs_rest) (G : ProofFrag C h₀ ghs) :
    (F.plugFirst heq G).litVars = F.litVars ∪ G.litVars := by
  simp [ProofFrag.litVars, F.plugFirst_lits heq G, image_union]

theorem ProofFrag.plugFirst_litVars_card {C : DNNF Gate X} {g h₀ : Gate} {hs hs_rest ghs : List Gate}
    (F : ProofFrag C g hs) (heq : hs = h₀ :: hs_rest) (G : ProofFrag C h₀ ghs) :
    (F.plugFirst heq G).litVars.card = F.litVars.card + G.litVars.card := by
  rw [F.plugFirst_litVars heq G]
  refine card_union_of_disjoint ?_
  have hsub : G.litVars ⊆ C.holeSupport hs := by
    rw [heq]
    exact G.litVars_subset_support.trans (subset_union_left)
  exact F.disjoint_litVars_holeSupport.mono_right hsub

/-! ### Bottom-Up Cutting of Binary-AND DNNF Proof Trees -/

/-- A node payload in a rose tree of DNNF proof fragments. -/
structure FragNode (C : DNNF Gate X) where
  gate : Gate
  holes : List Gate
  frag : ProofFrag C gate holes

/-- Structural validity of a rose tree of proof fragments: each node's hole list
matches the root gates of its children in order. -/
def ValidFragTree (C : DNNF Gate X) : RoseTree (FragNode C) → Prop
  | .node n cs =>
    n.holes = cs.map (fun c => c.val.gate) ∧ ∀ c ∈ cs, ValidFragTree C c

theorem ValidFragTree.node_iff {C : DNNF Gate X} {n : FragNode C} {cs : List (RoseTree (FragNode C))} :
    ValidFragTree C (.node n cs) ↔
      n.holes = cs.map (fun c => c.val.gate) ∧ ∀ c ∈ cs, ValidFragTree C c := by
  rw [ValidFragTree]

theorem ValidFragTree.subtree {C : DNNF Gate X} {sub t : RoseTree (FragNode C)}
    (ht : ValidFragTree C t) (hsub : RoseTree.Subtree sub t) :
    ValidFragTree C sub := by
  induction hsub with
  | refl => exact ht
  | child hc _ ih =>
    rw [ValidFragTree.node_iff] at ht
    exact ih (ht.2 _ hc)

/-- Union of all literal leaves across a rose tree of fragments. -/
def fragTreeLits (C : DNNF Gate X) (t : RoseTree (FragNode C)) : Finset (X × Bool) :=
  (t.preorder.map fun n => n.frag.lits).foldr (· ∪ ·) ∅

/-- Union of all literal leaves across a forest of fragment trees. -/
def fragForestLits (C : DNNF Gate X) (cs : List (RoseTree (FragNode C))) : Finset (X × Bool) :=
  ((RoseTree.preorderList cs).map fun n => n.frag.lits).foldr (· ∪ ·) ∅

private theorem foldr_union_append {α : Type} [DecidableEq α] (l₁ l₂ : List (Finset α)) :
    (l₁ ++ l₂).foldr (· ∪ ·) ∅ = l₁.foldr (· ∪ ·) ∅ ∪ l₂.foldr (· ∪ ·) ∅ := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => simp [ih, union_assoc]

theorem fragTreeLits_node (C : DNNF Gate X) (n : FragNode C) (cs : List (RoseTree (FragNode C))) :
    fragTreeLits C (.node n cs) = n.frag.lits ∪ fragForestLits C cs := by
  simp [fragTreeLits, fragForestLits, RoseTree.preorder_node]

theorem fragForestLits_nil (C : DNNF Gate X) :
    fragForestLits C [] = ∅ := rfl

theorem fragForestLits_cons (C : DNNF Gate X) (c : RoseTree (FragNode C))
    (cs : List (RoseTree (FragNode C))) :
    fragForestLits C (c :: cs) = fragTreeLits C c ∪ fragForestLits C cs := by
  rw [fragForestLits, fragTreeLits, fragForestLits, RoseTree.preorderList_cons,
    List.map_append]
  exact foldr_union_append _ _

theorem fragForestLits_append (C : DNNF Gate X) (cs₁ cs₂ : List (RoseTree (FragNode C))) :
    fragForestLits C (cs₁ ++ cs₂) = fragForestLits C cs₁ ∪ fragForestLits C cs₂ := by
  rw [fragForestLits, fragForestLits, fragForestLits, RoseTree.preorderList_append,
    List.map_append]
  exact foldr_union_append _ _

/-- Result of bottom-up cutting a complete proof tree `P`: a residual fragment `rem` with
fewer than `B` literal leaves, and a forest of already-cut valid fragment trees each having
between `B` and `2*B` literal leaves. -/
structure CutState (C : DNNF Gate X) (g : Gate) (B : ℕ) {hs : List Gate} (P : ProofFrag C g hs) where
  holes : List Gate
  rem : ProofFrag C g holes
  children : List (RoseTree (FragNode C))
  hholes : holes = children.map (fun c => c.val.gate)
  hvalid : ∀ c ∈ children, ValidFragTree C c
  hrem : rem.litVars.card < B
  hbounds : ∀ c ∈ children, ∀ n ∈ c.preorder,
    B ≤ n.frag.litVars.card ∧ n.frag.litVars.card ≤ 2 * B
  hlits : rem.lits ∪ fragForestLits C children = P.lits

/-- Bottom-up cutting pass on a complete proof tree of a binary-AND DNNF. -/
def cutAux (C : DNNF Gate X) (hbin : C.IsBinaryAnd) (B : ℕ) (hB : 1 ≤ B) :
    ∀ {g : Gate} {hs : List Gate} (P : ProofFrag C g hs), hs = [] → CutState C g B P
  | _, _, .hole _, hnil => nomatch hnil
  | g, _, .constTrue _ hk, _ =>
    { holes := []
      rem := .constTrue g hk
      children := []
      hholes := rfl
      hvalid := fun _ h => by cases h
      hrem := by rw [ProofFrag.litVars_constTrue]; simp; omega
      hbounds := fun _ h => by cases h
      hlits := by simp [fragForestLits_nil, ProofFrag.lits] }
  | g, _, .lit _ x b hk, _ =>
    if h1 : 1 < B then
      { holes := []
        rem := .lit g x b hk
        children := []
        hholes := rfl
        hvalid := fun _ h => by cases h
        hrem := by rw [ProofFrag.litVars_lit]; simpa using h1
        hbounds := fun _ h => by cases h
        hlits := by simp [fragForestLits_nil, ProofFrag.lits] }
    else
      let leafNode : RoseTree (FragNode C) := .node ⟨g, [], .lit g x b hk⟩ []
      { holes := [g]
        rem := .hole g
        children := [leafNode]
        hholes := rfl
        hvalid := fun c hc => by
          simp only [List.mem_singleton] at hc
          subst hc
          rw [ValidFragTree.node_iff]
          exact ⟨rfl, fun _ h => by cases h⟩
        hrem := by rw [ProofFrag.litVars_hole]; simp; omega
        hbounds := fun c hc n hn => by
          simp only [List.mem_singleton] at hc
          subst hc
          simp only [leafNode, RoseTree.preorder_node, RoseTree.preorderList_nil,
            List.mem_singleton] at hn
          subst hn
          rw [ProofFrag.litVars_lit, card_singleton]
          omega
        hlits := by
          simp [leafNode, fragForestLits_cons, fragForestLits_nil, fragTreeLits_node,
            ProofFrag.lits] }
  | _, _, .orStep cs hk hmem sub, hnil =>
    let r := cutAux C hbin B hB sub hnil
    { holes := r.holes
      rem := .orStep cs hk hmem r.rem
      children := r.children
      hholes := r.hholes
      hvalid := r.hvalid
      hrem := r.hrem
      hbounds := r.hbounds
      hlits := r.hlits }
  | g, _, .andStep (cs := cs) (hss := hss) hk subs, hnil =>
    match cs, hss, subs, hk, hnil with
    | [], [], .nil, hk, _ =>
      { holes := []
        rem := .andStep hk .nil
        children := []
        hholes := rfl
        hvalid := fun _ h => by cases h
        hrem := by rw [ProofFrag.litVars_andStep_nil]; simp; omega
        hbounds := fun _ h => by cases h
        hlits := by simp [fragForestLits_nil, ProofFrag.lits, ProofFragList.lits] }
    | [c₁], [hs₁], .cons f₁ .nil, hk, hnil =>
      have hnil₁ : hs₁ = [] := by simpa using hnil
      let r₁ := cutAux C hbin B hB f₁ hnil₁
      { holes := [r₁.holes].flatten
        rem := .andStep hk (.cons r₁.rem .nil)
        children := r₁.children
        hholes := by simpa using r₁.hholes
        hvalid := r₁.hvalid
        hrem := by rw [ProofFrag.litVars_andStep_one]; exact r₁.hrem
        hbounds := r₁.hbounds
        hlits := by
          simpa [ProofFrag.lits, ProofFragList.lits] using r₁.hlits }
    | [c₁, c₂], [hs₁, hs₂], .cons f₁ (.cons f₂ .nil), hk, hnil =>
      have hnil' : hs₁ ++ hs₂ = [] := by simpa using hnil
      have hnil₁ : hs₁ = [] := (List.append_eq_nil_iff.mp hnil').1
      have hnil₂ : hs₂ = [] := (List.append_eq_nil_iff.mp hnil').2
      let r₁ := cutAux C hbin B hB f₁ hnil₁
      let r₂ := cutAux C hbin B hB f₂ hnil₂
      let comb : ProofFrag C g ([r₁.holes, r₂.holes].flatten) :=
        .andStep hk (.cons r₁.rem (.cons r₂.rem .nil))
      let ch_comb := r₁.children ++ r₂.children
      have hholes_comb : [r₁.holes, r₂.holes].flatten = ch_comb.map (fun c => c.val.gate) := by
        simp [ch_comb, List.map_append, r₁.hholes, r₂.hholes]
      have hvalid_comb : ∀ c ∈ ch_comb, ValidFragTree C c := by
        intro c hc
        rcases List.mem_append.mp hc with hc₁ | hc₂
        · exact r₁.hvalid c hc₁
        · exact r₂.hvalid c hc₂
      have hbounds_comb : ∀ c ∈ ch_comb, ∀ n ∈ c.preorder,
          B ≤ n.frag.litVars.card ∧ n.frag.litVars.card ≤ 2 * B := by
        intro c hc n hn
        rcases List.mem_append.mp hc with hc₁ | hc₂
        · exact r₁.hbounds c hc₁ n hn
        · exact r₂.hbounds c hc₂ n hn
      have hlits_comb : comb.lits ∪ fragForestLits C ch_comb =
          (ProofFrag.andStep hk (.cons f₁ (.cons f₂ .nil))).lits := by
        simp only [comb, ch_comb, ProofFrag.lits, ProofFragList.lits, union_empty,
          fragForestLits_append]
        rw [← r₁.hlits, ← r₂.hlits]
        ext p; simp [or_assoc, or_left_comm, or_comm]
      have hcard_comb : comb.litVars.card = r₁.rem.litVars.card + r₂.rem.litVars.card :=
        ProofFrag.litVars_andStep_two_card hk r₁.rem r₂.rem
      if hlt : comb.litVars.card < B then
        { holes := [r₁.holes, r₂.holes].flatten
          rem := comb
          children := ch_comb
          hholes := hholes_comb
          hvalid := hvalid_comb
          hrem := hlt
          hbounds := hbounds_comb
          hlits := hlits_comb }
      else
        let cutNode : RoseTree (FragNode C) :=
          .node ⟨g, [r₁.holes, r₂.holes].flatten, comb⟩ ch_comb
        { holes := [g]
          rem := .hole g
          children := [cutNode]
          hholes := rfl
          hvalid := fun c hc => by
            simp only [List.mem_singleton] at hc
            subst hc
            rw [ValidFragTree.node_iff]
            exact ⟨hholes_comb, hvalid_comb⟩
          hrem := by rw [ProofFrag.litVars_hole]; simp; omega
          hbounds := fun c hc n hn => by
            simp only [List.mem_singleton] at hc
            subst hc
            rw [RoseTree.preorder_node] at hn
            rcases List.mem_cons.mp hn with rfl | hn'
            · dsimp only
              have hr1 := r₁.hrem
              have hr2 := r₂.hrem
              omega
            · simp only [RoseTree.preorderList, List.mem_flatten, List.mem_map] at hn'
              obtain ⟨_, ⟨c', hc', rfl⟩, hnc'⟩ := hn'
              exact hbounds_comb c' hc' n hnc'
          hlits := by
            rw [fragForestLits_cons, fragForestLits_nil, fragTreeLits_node]
            simpa [ProofFrag.lits] using hlits_comb }
    | _ :: _ :: _ :: _, _, _, hk, _ =>
      absurd (hbin g _ hk) (by simp)

/-- A proof-tree decomposition of a DNNF into `m + 1` fragments arranged on a preorder `Tree m`. -/
structure TreeDecomp (C : DNNF Gate X) (m : ℕ) where
  T : Tree m
  gate : Fin (m + 1) → Gate
  hroot : gate 0 = C.root
  frags : ∀ v : Fin (m + 1),
    ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ)

namespace TreeDecomp
variable {C : DNNF Gate X} {m : ℕ}

/-- A truth table satisfies a decomposition if it satisfies every fragment. -/
def Satisfies (d : C.TreeDecomp m) (table : X → Bool) : Prop :=
  ∀ v : Fin (m + 1), (d.frags v).Satisfies table

/-- The canonical full-support mask of fragment `v` in `d`. -/
def mask [Fintype X] (d : C.TreeDecomp m) (v : Fin (m + 1)) : Finset X :=
  C.treeFragMask d.T d.gate v

/-- The set of all variables tested by literal leaves of `d`. -/
def testedVars (d : C.TreeDecomp m) : Finset X :=
  univ.biUnion fun v => (d.frags v).litVars

end TreeDecomp

/-- Main proof-tree fragment cutting theorem for binary-AND DNNFs (Paper.typ Section 5):
any complete proof tree with at least `B ≥ 1` literal leaves cuts bottom-up into a rooted
`Tree m` of `m + 1` fragments with matching gate IDs on every edge, where every fragment
has between `B` and `3*B` literal leaves (every non-root fragment has at most `2*B` leaves),
the union of fragment literal variables equals `P.litVars`, and any assignment satisfying `P`
satisfies every fragment. -/
theorem cutProofTree (C : DNNF Gate X) (hbin : C.IsBinaryAnd) (B : ℕ) (hB : 1 ≤ B)
    (P : ProofFrag C C.root []) (hP : B ≤ P.litVars.card) :
    ∃ (m : ℕ) (d : C.TreeDecomp m),
      (∀ v : Fin (m + 1), B ≤ (d.frags v).litVars.card ∧ (d.frags v).litVars.card ≤ 3 * B) ∧
      (∀ v : Fin (m + 1), v ≠ 0 → (d.frags v).litVars.card ≤ 2 * B) ∧
      d.testedVars = P.litVars ∧
      (∀ table : X → Bool, P.Satisfies table → d.Satisfies table) := by
  let r := cutAux C hbin B hB P rfl
  have hch_ne : r.children ≠ [] := by
    intro hnil
    have hl : r.rem.lits = P.lits := by
      have := r.hlits
      rw [hnil, fragForestLits_nil, union_empty] at this
      exact this
    have hv : r.rem.litVars = P.litVars := by simp [ProofFrag.litVars, hl]
    have := r.hrem
    rw [hv] at this
    omega
  cases hch : r.children with
  | nil => exact absurd hch hch_ne
  | cons c₀ cs_rest =>
    cases hc₀ : c₀ with
    | node n₀ gcs =>
      have hholes_eq : r.holes = n₀.gate :: cs_rest.map (fun c => c.val.gate) := by
        simpa [hch, hc₀, RoseTree.val] using r.hholes
      let merged : ProofFrag C C.root (n₀.holes ++ cs_rest.map (fun c => c.val.gate)) :=
        r.rem.plugFirst hholes_eq n₀.frag
      let rootNode : FragNode C := ⟨C.root, n₀.holes ++ cs_rest.map (fun c => c.val.gate), merged⟩
      let rt : RoseTree (FragNode C) := .node rootNode (gcs ++ cs_rest)
      have hc₀_valid : ValidFragTree C c₀ := r.hvalid c₀ (by rw [hch]; exact List.mem_cons_self ..)
      rw [hc₀, ValidFragTree.node_iff] at hc₀_valid
      have hrt_valid : ValidFragTree C rt := by
        rw [ValidFragTree.node_iff]
        refine ⟨?_, ?_⟩
        · simp [rootNode, List.map_append, hc₀_valid.1]
        · intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hc₀_valid.2 c h1
          · exact r.hvalid c (by rw [hch]; exact List.mem_cons_of_mem _ h2)
      have hn₀_bounds : B ≤ n₀.frag.litVars.card ∧ n₀.frag.litVars.card ≤ 2 * B := by
        have := r.hbounds c₀ (by rw [hch]; exact List.mem_cons_self ..) n₀
          (by rw [hc₀, RoseTree.preorder_node]; exact List.mem_cons_self ..)
        exact this
      have hmerged_bounds : B ≤ merged.litVars.card ∧ merged.litVars.card ≤ 3 * B := by
        have hcard := r.rem.plugFirst_litVars_card hholes_eq n₀.frag
        have hrem := r.hrem
        change B ≤ (r.rem.plugFirst hholes_eq n₀.frag).litVars.card ∧
          (r.rem.plugFirst hholes_eq n₀.frag).litVars.card ≤ 3 * B
        omega
      have hch_bounds : ∀ c ∈ gcs ++ cs_rest, ∀ n ∈ c.preorder,
          B ≤ n.frag.litVars.card ∧ n.frag.litVars.card ≤ 2 * B := by
        intro c hc n hn
        rcases List.mem_append.mp hc with h1 | h2
        · apply r.hbounds c₀ (by rw [hch]; exact List.mem_cons_self ..) n
          rw [hc₀, RoseTree.preorder_node]
          apply List.mem_cons_of_mem
          simp only [RoseTree.preorderList, List.mem_flatten, List.mem_map]
          exact ⟨_, ⟨c, h1, rfl⟩, hn⟩
        · exact r.hbounds c (by rw [hch]; exact List.mem_cons_of_mem _ h2) n hn
      have hrt_lits : fragTreeLits C rt = P.lits := by
        rw [fragTreeLits_node, fragForestLits_append]
        have hm : rootNode.frag.lits = r.rem.lits ∪ n₀.frag.lits :=
          r.rem.plugFirst_lits hholes_eq n₀.frag
        rw [hm]
        have hr := r.hlits
        rw [hch, fragForestLits_cons, hc₀, fragTreeLits_node] at hr
        rw [← hr]
        ext p; simp [or_assoc, or_comm]
      let m := rt.size - 1
      have hsize : rt.size = m + 1 := by have := rt.size_pos; omega
      let T : Tree m := rt.toTree hsize
      let fn : Fin (m + 1) → FragNode C := rt.toFun hsize
      let gate : Fin (m + 1) → Gate := fun v => (fn v).gate
      have hroot : gate 0 = C.root := by
        change (rt.toFun hsize 0).gate = C.root
        rw [rt.toFun_zero hsize]
        rfl
      have hholes_v : ∀ v : Fin (m + 1),
          (fn v).holes = (childEdges T v).map (fun e => gate e.succ) := by
        intro v
        obtain ⟨sub, h0, hgt, hval, hch_v⟩ := rt.toTree_spec hsize v
        have hsub_valid : ValidFragTree C sub := by
          by_cases hv : v = 0
          · rw [h0 hv]; exact hrt_valid
          · exact hrt_valid.subtree (hgt hv).toSubtree
        have hsub_holes : sub.val.holes = sub.children.map (fun c => c.val.gate) := by
          cases sub with
          | node _ _ => exact (ValidFragTree.node_iff.mp hsub_valid).1
        change (rt.toFun hsize v).holes = (childEdges T v).map (fun e => (rt.toFun hsize e.succ).gate)
        rw [hval, hsub_holes]
        have hmap := congrArg (List.map FragNode.gate) hch_v
        simpa [List.map_map, Function.comp_def] using hmap.symm
      let frags : ∀ v : Fin (m + 1),
          ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ) :=
        fun v => (hholes_v v) ▸ (fn v).frag
      let d : C.TreeDecomp m := ⟨T, gate, hroot, frags⟩
      have hfrag_lits : ∀ v, (d.frags v).lits = (fn v).frag.lits := fun v =>
        ProofFrag.lits_cast (hholes_v v) (fn v).frag
      have hfrag_litVars : ∀ v, (d.frags v).litVars = (fn v).frag.litVars := fun v => by
        simp [ProofFrag.litVars, hfrag_lits v]
      have hnonroot : ∀ v : Fin (m + 1), v ≠ 0 →
          B ≤ (d.frags v).litVars.card ∧ (d.frags v).litVars.card ≤ 2 * B := by
        intro v hv
        obtain ⟨sub, _, hgt, hval, _⟩ := rt.toTree_spec hsize v
        obtain ⟨c, hc, hsub_c⟩ := hgt hv
        rw [hfrag_litVars v]
        change B ≤ (rt.toFun hsize v).frag.litVars.card ∧ (rt.toFun hsize v).frag.litVars.card ≤ 2 * B
        rw [hval]
        exact hch_bounds c hc sub.val hsub_c.mem_preorder
      have hbiUnion_lits : univ.biUnion (fun v : Fin (m + 1) => (d.frags v).lits) = P.lits := by
        rw [← hrt_lits]
        ext p
        simp only [mem_biUnion, mem_univ, true_and, hfrag_lits, fragTreeLits]
        have hfold : ∀ (ls : List (Finset (X × Bool))),
            p ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ ls, p ∈ s := by
          intro ls
          induction ls with
          | nil => simp
          | cons s ls ih => simp [ih]
        rw [hfold]
        constructor
        · rintro ⟨v, hp⟩
          refine ⟨(fn v).frag.lits, List.mem_map.mpr ⟨fn v, ?_, rfl⟩, hp⟩
          rw [← rt.ofFn_toFun hsize]
          exact List.mem_ofFn.mpr ⟨v, rfl⟩
        · rintro ⟨s, hs, hp⟩
          obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
          rw [← rt.ofFn_toFun hsize] at hn
          obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hn
          exact ⟨v, hp⟩
      refine ⟨m, d, ?_, ?_, ?_, ?_⟩
      · intro v
        by_cases hv : v = 0
        · subst hv
          rw [hfrag_litVars 0]
          change B ≤ (rt.toFun hsize 0).frag.litVars.card ∧ (rt.toFun hsize 0).frag.litVars.card ≤ 3 * B
          rw [rt.toFun_zero hsize]
          exact hmerged_bounds
        · have h := hnonroot v hv
          omega
      · intro v hv
        exact (hnonroot v hv).2
      · unfold TreeDecomp.testedVars ProofFrag.litVars
        rw [← hbiUnion_lits]
        ext x
        simp only [mem_biUnion, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨v, p, hp, rfl⟩
          exact ⟨p, ⟨v, hp⟩, rfl⟩
        · rintro ⟨p, ⟨v, hp⟩, rfl⟩
          exact ⟨v, p, hp, rfl⟩
      · intro table hsat v p hp
        apply hsat p
        rw [← hbiUnion_lits]
        exact mem_biUnion.mpr ⟨v, mem_univ _, hp⟩

/-! ## Fragment Count and Mask Size Bounds -/

/-- Lower bound on each canonical DNNF fragment mask size: at least `B` variables. -/
theorem treeFragMask_card_ge [Fintype X] (C : DNNF Gate X) {m B : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate)
    (frags : ∀ v : Fin (m + 1),
      ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ))
    (hlo : ∀ v, B ≤ (frags v).litVars.card) (v : Fin (m + 1)) :
    B ≤ (C.treeFragMask T gate v).card := by
  have hsub := (C.treeFragMask_of_frags T gate frags).2.2 v
  exact (hlo v).trans (card_le_card hsub)

/-- Upper bound on each canonical DNNF fragment mask size: at most `hi + O`, where `O`
is the number of variables not tested by any fragment. -/
theorem treeFragMask_card_le [Fintype X] (C : DNNF Gate X) {m hi : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate)
    (frags : ∀ v : Fin (m + 1),
      ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ))
    (hhi : ∀ v, (frags v).litVars.card ≤ hi) (v : Fin (m + 1)) :
    (C.treeFragMask T gate v).card ≤
      hi + (univ \ univ.biUnion (fun u : Fin (m + 1) => (frags u).litVars)).card := by
  obtain ⟨hdisj, _, hlit_sub⟩ := C.treeFragMask_of_frags T gate frags
  have hextra : C.treeFragMask T gate v \ (frags v).litVars ⊆
      univ \ univ.biUnion (fun u : Fin (m + 1) => (frags u).litVars) := by
    intro x hx
    obtain ⟨hxm, hxnot⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_univ x, ?_⟩
    intro htest
    obtain ⟨u, _, hxu⟩ := mem_biUnion.mp htest
    have huv : u ≠ v := fun h => hxnot (h ▸ hxu)
    exact disjoint_left.mp (hdisj huv) (hlit_sub u hxu) hxm
  have hsplit : (C.treeFragMask T gate v).card =
      (frags v).litVars.card + (C.treeFragMask T gate v \ (frags v).litVars).card := by
    rw [card_sdiff_of_subset (hlit_sub v)]
    have := card_le_card (hlit_sub v)
    omega
  rw [hsplit]
  exact Nat.add_le_add (hhi v) (card_le_card hextra)

/-- Specialization of `treeFragMask_card_ge` and `treeFragMask_card_le` for `[B, 3*B]` fragments. -/
theorem treeFragMask_card_bounds [Fintype X] (C : DNNF Gate X) {m B : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate)
    (frags : ∀ v : Fin (m + 1),
      ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ))
    (hbounds : ∀ v, B ≤ (frags v).litVars.card ∧ (frags v).litVars.card ≤ 3 * B)
    (v : Fin (m + 1)) :
    B ≤ (C.treeFragMask T gate v).card ∧
      (C.treeFragMask T gate v).card ≤
        3 * B + (univ \ univ.biUnion (fun u : Fin (m + 1) => (frags u).litVars)).card :=
  ⟨C.treeFragMask_card_ge T gate frags (fun u => (hbounds u).1) v,
   C.treeFragMask_card_le T gate frags (fun u => (hbounds u).2) v⟩

/-- Fragment count bounds: `(m + 1) * B ≤ tested.card ≤ (m + 1) * (3 * B)` and
`Fintype.card X ≤ (m + 1) * (3 * B) + O`, where `O` is the number of untested variables. -/
theorem treeFrag_count_bounds [Fintype X] (C : DNNF Gate X) {m B : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate)
    (frags : ∀ v : Fin (m + 1),
      ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ))
    (hbounds : ∀ v, B ≤ (frags v).litVars.card ∧ (frags v).litVars.card ≤ 3 * B) :
    let tested := univ.biUnion (fun u : Fin (m + 1) => (frags u).litVars)
    (m + 1) * B ≤ tested.card ∧
      tested.card ≤ (m + 1) * (3 * B) ∧
      (m + 1) * B ≤ Fintype.card X ∧
      Fintype.card X ≤ (m + 1) * (3 * B) + (univ \ tested).card := by
  intro tested
  obtain ⟨hdisj, _, hlit_sub⟩ := C.treeFragMask_of_frags T gate frags
  have hpw : (↑(univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
      (fun u => (frags u).litVars) := fun u _ v _ huv =>
    (hdisj huv).mono (hlit_sub u) (hlit_sub v)
  have hcard : tested.card = ∑ u : Fin (m + 1), (frags u).litVars.card :=
    card_biUnion hpw
  have hlo : (m + 1) * B ≤ tested.card := by
    rw [hcard]
    calc
      (m + 1) * B = ∑ _u : Fin (m + 1), B := by simp
      _ ≤ ∑ u : Fin (m + 1), (frags u).litVars.card :=
        sum_le_sum fun u _ => (hbounds u).1
  have hhi : tested.card ≤ (m + 1) * (3 * B) := by
    rw [hcard]
    calc
      ∑ u : Fin (m + 1), (frags u).litVars.card ≤ ∑ _u : Fin (m + 1), (3 * B) :=
        sum_le_sum fun u _ => (hbounds u).2
      _ = (m + 1) * (3 * B) := by simp
  have hle_univ : tested.card ≤ Fintype.card X := by
    simpa [card_univ] using card_le_card (subset_univ tested)
  have hsum_univ : tested.card + (univ \ tested).card = Fintype.card X := by
    rw [card_sdiff_of_subset (subset_univ tested), card_univ]
    omega
  exact ⟨hlo, hhi, hlo.trans hle_univ, by omega⟩

end DNNF

/-! ## Subtree Sizes on `Tree m` -/

namespace Tree
variable {m : ℕ}

/-- Ancestor relation on `Tree m`: `isAnc T v u` holds when `v` is an ancestor of `u`
(including `v = u`). -/
def isAnc (T : Tree m) (v u : Fin (m + 1)) : Prop :=
  v = u ∨ ∃ h : u ≠ 0, isAnc T v (T.parent (u.pred h))
termination_by u.val
decreasing_by
  have hlt := T.earlier (u.pred h)
  rw [Fin.succ_pred] at hlt
  exact hlt

theorem isAnc_refl (T : Tree m) (v : Fin (m + 1)) : T.isAnc v v := by
  rw [isAnc]; exact Or.inl rfl

theorem isAnc_le (T : Tree m) {v u : Fin (m + 1)} (h : T.isAnc v u) : v ≤ u := by
  suffices aux : ∀ k (u : Fin (m + 1)), u.val = k → T.isAnc v u → v ≤ u from
    aux u.val u rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hanc
    rw [isAnc] at hanc
    rcases hanc with rfl | ⟨hne, hp⟩
    · exact le_rfl
    · have hlt : T.parent (u.pred hne) < u := by
        simpa [Fin.succ_pred] using T.earlier (u.pred hne)
      exact (ih _ (hu ▸ hlt) _ rfl hp).trans hlt.le

theorem isAnc_zero (T : Tree m) (u : Fin (m + 1)) : T.isAnc 0 u := by
  suffices aux : ∀ k (u : Fin (m + 1)), u.val = k → T.isAnc 0 u from aux u.val u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu
    rw [isAnc]
    by_cases h0 : u = 0
    · exact Or.inl h0.symm
    · refine Or.inr ⟨h0, ih _ ?_ _ rfl⟩
      have hlt : T.parent (u.pred h0) < u := by
        simpa [Fin.succ_pred] using T.earlier (u.pred h0)
      exact hu ▸ hlt

theorem isAnc_of_child (T : Tree m) {v u : Fin (m + 1)} {e : Fin m}
    (hpe : T.parent e = v) (hu : T.isAnc e.succ u) : T.isAnc v u := by
  suffices aux : ∀ k (u : Fin (m + 1)), u.val = k → T.isAnc e.succ u → T.isAnc v u from
    aux u.val u rfl hu
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hanc
    rw [isAnc] at hanc
    rcases hanc with rfl | ⟨hne, hp⟩
    · rw [isAnc]
      refine Or.inr ⟨Fin.succ_ne_zero e, ?_⟩
      simpa [Fin.pred_succ, hpe] using T.isAnc_refl v
    · rw [isAnc]
      refine Or.inr ⟨hne, ih _ ?_ _ rfl hp⟩
      have hlt : T.parent (u.pred hne) < u := by
        simpa [Fin.succ_pred] using T.earlier (u.pred hne)
      exact hu ▸ hlt

theorem isAnc_iff_child (T : Tree m) {v u : Fin (m + 1)} (hne : v ≠ u) :
    T.isAnc v u ↔ ∃ e : Fin m, T.parent e = v ∧ T.isAnc e.succ u := by
  constructor
  · suffices aux : ∀ k (u : Fin (m + 1)), u.val = k → v ≠ u → T.isAnc v u →
        ∃ e : Fin m, T.parent e = v ∧ T.isAnc e.succ u from
      aux u.val u rfl hne
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu hne hanc
      rw [isAnc] at hanc
      rcases hanc with rfl | ⟨hu0, hp⟩
      · exact absurd rfl hne
      · let e := u.pred hu0
        have he_succ : e.succ = u := Fin.succ_pred u hu0
        by_cases hpv : T.parent e = v
        · exact ⟨e, hpv, he_succ ▸ T.isAnc_refl u⟩
        · have hlt : T.parent e < u := he_succ ▸ T.earlier e
          obtain ⟨e', hpe', he'p⟩ := ih _ (hu ▸ hlt) _ rfl (Ne.symm hpv) hp
          refine ⟨e', hpe', ?_⟩
          rw [isAnc]
          exact Or.inr ⟨hu0, he'p⟩
  · rintro ⟨e, hpe, hu⟩
    exact T.isAnc_of_child hpe hu

theorem isAnc_child_unique (T : Tree m) {v u : Fin (m + 1)} {e₁ e₂ : Fin m}
    (hp₁ : T.parent e₁ = v) (hp₂ : T.parent e₂ = v)
    (h₁ : T.isAnc e₁.succ u) (h₂ : T.isAnc e₂.succ u) : e₁ = e₂ := by
  suffices aux : ∀ k (u : Fin (m + 1)), u.val = k →
      T.isAnc e₁.succ u → T.isAnc e₂.succ u → e₁ = e₂ from
    aux u.val u rfl h₁ h₂
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu ha₁ ha₂
    rw [isAnc] at ha₁ ha₂
    rcases ha₁ with rfl | ⟨hu0, hp₁'⟩
    · rcases ha₂ with heq | ⟨_, hp₂'⟩
      · exact Fin.succ_injective _ heq.symm
      · exfalso
        have hle := T.isAnc_le hp₂'
        have hlt : T.parent e₁ < e₂.succ := hp₁ ▸ hp₂ ▸ T.earlier e₂
        have : T.parent (e₁.succ.pred (Fin.succ_ne_zero e₁)) = T.parent e₁ := by simp
        rw [this] at hle
        exact not_lt_of_ge hle hlt
    · rcases ha₂ with rfl | ⟨_, hp₂'⟩
      · exfalso
        have hle := T.isAnc_le hp₁'
        have hlt : T.parent e₂ < e₁.succ := hp₂ ▸ hp₁ ▸ T.earlier e₁
        have : T.parent (e₂.succ.pred (Fin.succ_ne_zero e₂)) = T.parent e₂ := by simp
        rw [this] at hle
        exact not_lt_of_ge hle hlt
      · have hlt : T.parent (u.pred hu0) < u := by
          simpa [Fin.succ_pred] using T.earlier (u.pred hu0)
        exact ih _ (hu ▸ hlt) _ rfl hp₁' hp₂'

/-- The set of descendants of `v` in `T` (including `v`). -/
def desc (T : Tree m) (v : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  univ.filter fun u => T.isAnc v u

/-- Subtree fragment count of vertex `v` in `T`. -/
def subtreeSize (T : Tree m) (v : Fin (m + 1)) : ℕ :=
  (T.desc v).card

theorem subtreeSize_pos (T : Tree m) (v : Fin (m + 1)) : 1 ≤ T.subtreeSize v := by
  exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, T.isAnc_refl v⟩⟩

theorem subtreeSize_root (T : Tree m) : T.subtreeSize 0 = m + 1 := by
  have h : T.desc 0 = univ := by
    ext u; simp [desc, T.isAnc_zero u]
  simp [subtreeSize, h]

theorem subtreeSize_le (T : Tree m) (v : Fin (m + 1)) : T.subtreeSize v ≤ m + 1 := by
  simpa [subtreeSize] using card_le_univ (T.desc v)

theorem subtreeSize_lt_root (T : Tree m) {v : Fin (m + 1)} (hv : v ≠ 0) :
    T.subtreeSize v < m + 1 := by
  rw [← T.subtreeSize_root]
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  refine ⟨fun u _ => mem_filter.mpr ⟨mem_univ _, T.isAnc_zero u⟩, fun heq => ?_⟩
  have h0 : (0 : Fin (m + 1)) ∈ T.desc v := by
    rw [heq]; exact mem_filter.mpr ⟨mem_univ _, T.isAnc_zero 0⟩
  have hle : v ≤ 0 := T.isAnc_le (mem_filter.mp h0).2
  exact hv (le_antisymm hle (Fin.zero_le v))

theorem subtreeSize_eq (T : Tree m) (v : Fin (m + 1)) :
    T.subtreeSize v = 1 + ((DNNF.childEdges T v).map fun e => T.subtreeSize e.succ).sum := by
  let childrenSet : Finset (Fin m) := univ.filter fun e : Fin m => T.parent e = v
  have hpart : T.desc v = insert v (childrenSet.biUnion fun e => T.desc e.succ) := by
    ext u
    simp only [desc, childrenSet, mem_filter, mem_univ, true_and, mem_insert, mem_biUnion]
    by_cases hvu : u = v
    · subst hvu; simp [T.isAnc_refl]
    · simp only [hvu, false_or]
      exact T.isAnc_iff_child (Ne.symm hvu)
  have hv_not : v ∉ childrenSet.biUnion (fun e => T.desc e.succ) := by
    intro hmem
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hmem
    have hpe : T.parent e = v := (mem_filter.mp he).2
    have hle : e.succ ≤ v := T.isAnc_le (mem_filter.mp hve).2
    have hlt : v < e.succ := hpe ▸ T.earlier e
    exact not_lt_of_ge hle hlt
  have hdisj : (↑childrenSet : Set (Fin m)).PairwiseDisjoint (fun e => T.desc e.succ) := by
    intro e₁ he₁ e₂ he₂ hne
    refine disjoint_left.mpr fun u hu₁ hu₂ => hne ?_
    exact T.isAnc_child_unique (mem_filter.mp he₁).2 (mem_filter.mp he₂).2
      (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2
  have hcard : T.subtreeSize v = 1 + ∑ e ∈ childrenSet, T.subtreeSize e.succ := by
    unfold subtreeSize
    rw [hpart, card_insert_of_notMem hv_not, card_biUnion hdisj, Nat.add_comm]
  have htoFinset : (DNNF.childEdges T v).toFinset = childrenSet := by
    ext e
    simp [childrenSet, DNNF.mem_childEdges]
  rw [hcard, ← htoFinset, List.sum_toFinset _ (DNNF.childEdges_nodup T v)]

end Tree

/-! ## `Carrier` and `FragmentRules` for DNNF Proof-Tree Splicing -/

namespace DNNF
variable {Gate X A : Type} {m q H : ℕ}

/-- Decorated edge label: `(gate, subtreeSize - 1)`. -/
abbrev DecLabel (Gate : Type) (m : ℕ) := Gate × Fin (m + 1)

/-- Decorated label of vertex `v` in a `TreeDecomp`. -/
def TreeDecomp.decLabel {C : DNNF Gate X} (d : C.TreeDecomp m) (v : Fin (m + 1)) :
    DecLabel Gate m :=
  (d.gate v, ⟨d.T.subtreeSize v - 1, by
    have h1 := d.T.subtreeSize_pos v
    have h2 := d.T.subtreeSize_le v
    omega⟩)

/-- The `Carrier` induced by a family of `m + 1`-fragment DNNF decompositions,
decorated by `(gate ID, subtree fragment count)`. -/
def carrier (C : DNNF Gate X) (decomp : A → C.TreeDecomp m) :
    Carrier A (DecLabel Gate m) where
  labels a := univ.image (decomp a).decLabel
  size g := g.2.val + 1
  root a := (childEdges (decomp a).T 0).map fun e => (decomp a).decLabel e.succ
  children a g :=
    if h : ∃ v : Fin (m + 1), (decomp a).decLabel v = g then
      (childEdges (decomp a).T h.choose).map fun e => (decomp a).decLabel e.succ
    else []

theorem carrier_valid (C : DNNF Gate X) (decomp : A → C.TreeDecomp m) (s : Finset A) :
    (C.carrier decomp).Valid s (m + 1) where
  root_mem a _ g hg := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
    exact mem_image.mpr ⟨e.succ, mem_univ _, rfl⟩
  root_size a _ := by
    simp only [Carrier.mass, carrier, List.map_map]
    have hfn : ((fun g : DecLabel Gate m => g.2.val + 1) ∘
        fun e : Fin m => (decomp a).decLabel e.succ) =
        fun e : Fin m => (decomp a).T.subtreeSize e.succ := by
      funext e
      simp only [Function.comp_apply, TreeDecomp.decLabel]
      have := (decomp a).T.subtreeSize_pos e.succ
      omega
    rw [hfn, ← Tree.subtreeSize_eq, Tree.subtreeSize_root]
  child_mem a _ g _ h hh := by
    simp only [carrier] at hh
    split_ifs at hh with hex
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hh
      exact mem_image.mpr ⟨e.succ, mem_univ _, rfl⟩
    · cases hh
  child_size a _ g hg := by
    simp only [carrier, mem_image, mem_univ, true_and] at hg
    simp only [Carrier.mass, carrier, dite_eq_left hg, List.map_map]
    have hfn : ((fun g : DecLabel Gate m => g.2.val + 1) ∘
        fun e : Fin m => (decomp a).decLabel e.succ) =
        fun e : Fin m => (decomp a).T.subtreeSize e.succ := by
      funext e
      simp only [Function.comp_apply, TreeDecomp.decLabel]
      have := (decomp a).T.subtreeSize_pos e.succ
      omega
    rw [hfn, ← Tree.subtreeSize_eq]
    have hv : (decomp a).decLabel hg.choose = g := hg.choose_spec
    have hv2 : g.2.val = (decomp a).T.subtreeSize hg.choose - 1 := by
      simpa [TreeDecomp.decLabel] using (congrArg (fun x : DecLabel Gate m => x.2.val) hv).symm
    have hpos := (decomp a).T.subtreeSize_pos hg.choose
    omega

/-- The position of edge `e` among the ordered child edges of `T.parent e`. -/
def edgePos (T : Tree m) (e : Fin m) : ℕ :=
  (childEdges T (T.parent e)).idxOf e

/-- Local `FragmentRules` for DNNF proof-tree splicing:
- `vertex`: root matches root occurrence `0`, non-root matches non-root occurrence, and
  the child arity matches.
- `edge`: the child's gate matches the parent's hole gate at position `edgePos T e`. -/
def fragmentRules (C : DNNF Gate X) (decomp : A → C.TreeDecomp m) :
    FragmentRules A (Fin (m + 1)) m where
  vertex T v p :=
    (v = 0 ↔ p.2 = 0) ∧
    (childEdges T v).length = (childEdges (decomp p.1).T p.2).length
  edge T e p c :=
    ((childEdges (decomp p.1).T p.2).map fun e' => (decomp p.1).gate e'.succ)[edgePos T e]? =
      some ((decomp c.1).gate c.2)

/-- Every legal labeling under `DNNF.fragmentRules` yields matching hole lists, identical
canonical masks, and an accepted spliced truth table via `DNNF.treeFragMask_accepts`. -/
theorem fragmentRules_accepts [Fintype X] (C : DNNF Gate X) (decomp : A → C.TreeDecomp m)
    {s : Finset A} {f : A → X → Bool}
    (hsat : ∀ a ∈ s, (decomp a).Satisfies (f a))
    {T : Tree m} {w : Fin (m + 1) → A × Fin (m + 1)}
    (hw : (C.fragmentRules decomp).Legal T s w) :
    ∃ h : X → Bool, C.Accepts h ∧
      (Pairwise fun u v => Disjoint ((decomp (w u).1).mask (w u).2) ((decomp (w v).1).mask (w v).2)) ∧
      (∀ x : X, ∃ v : Fin (m + 1), x ∈ (decomp (w v).1).mask (w v).2) ∧
      (∀ v : Fin (m + 1), ∀ x ∈ (decomp (w v).1).mask (w v).2, h x = f (w v).1 x) := by
  let gate : Fin (m + 1) → Gate := fun v => (decomp (w v).1).gate (w v).2
  have hroot0 : (w 0).2 = 0 := ((hw.1 0).2.1).mp rfl
  have hroot : gate 0 = C.root := by
    change (decomp (w 0).1).gate (w 0).2 = C.root
    rw [hroot0, (decomp (w 0).1).hroot]
  have hholes_eq : ∀ v : Fin (m + 1),
      ((childEdges (decomp (w v).1).T (w v).2).map fun e' => (decomp (w v).1).gate e'.succ) =
        ((childEdges T v).map fun e => gate e.succ) := by
    intro v
    apply List.ext_getElem?
    intro k
    have hlen : (childEdges T v).length = (childEdges (decomp (w v).1).T (w v).2).length :=
      (hw.1 v).2.2
    by_cases hk : k < (childEdges T v).length
    · let e := (childEdges T v)[k]
      have he_mem : e ∈ childEdges T v := List.getElem_mem hk
      have hpe : T.parent e = v := (mem_childEdges T).mp he_mem
      have hidx : edgePos T e = k := by
        unfold edgePos
        rw [hpe]
        exact List.Nodup.idxOf_getElem (childEdges_nodup T v) k hk
      have hedge := hw.2 e
      simp only [fragmentRules, hpe, hidx] at hedge
      rw [hedge]
      rw [List.getElem?_map, List.getElem?_eq_getElem hk]
      rfl
    · have hk1 : (childEdges T v).length ≤ k := Nat.le_of_not_lt hk
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  let frags : ∀ v : Fin (m + 1),
      ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ) :=
    fun v => (hholes_eq v) ▸ (decomp (w v).1).frags (w v).2
  have hmask_eq : ∀ v : Fin (m + 1),
      C.treeFragMask T gate v = (decomp (w v).1).mask (w v).2 := by
    intro v
    unfold TreeDecomp.mask treeFragMask
    congr 1
    · unfold treeSupport
      have hiff : v = 0 ↔ (w v).2 = 0 := (hw.1 v).2.1
      by_cases hv : v = 0
      · rw [ite_eq_left hv, ite_eq_left (hiff.mp hv)]
      · rw [ite_eq_right hv, ite_eq_right (mt hiff.mpr hv)]
    · ext x
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      have hl : ∀ (T' : Tree m) (g' : Fin (m + 1) → Gate) (u : Fin (m + 1)),
          (∃ e : Fin m, T'.parent e = u ∧ x ∈ C.support (g' e.succ)) ↔
          ∃ g ∈ (childEdges T' u).map (fun e => g' e.succ), x ∈ C.support g := by
        intro T' g' u
        constructor
        · rintro ⟨e, hpe, hx⟩
          exact ⟨g' e.succ, List.mem_map.mpr ⟨e, (mem_childEdges T').mpr hpe, rfl⟩, hx⟩
        · rintro ⟨g, hg, hx⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
          exact ⟨e, (mem_childEdges T').mp he, hx⟩
      rw [hl T gate v, hl (decomp (w v).1).T (decomp (w v).1).gate (w v).2, hholes_eq v]
  obtain ⟨hdisj, hcover, _⟩ := C.treeFragMask_of_frags T gate frags
  have hex : ∀ x : X, ∃ v : Fin (m + 1), x ∈ C.treeFragMask T gate v := by
    intro x
    have hx : x ∈ univ.biUnion (C.treeFragMask T gate) := by rw [hcover]; exact mem_univ x
    obtain ⟨v, _, hxv⟩ := mem_biUnion.mp hx
    exact ⟨v, hxv⟩
  let h : X → Bool := fun x => f (w (hex x).choose).1 x
  have hagrees : ∀ v : Fin (m + 1), ∀ x ∈ C.treeFragMask T gate v, h x = f (w v).1 x := by
    intro v x hxv
    have hv_eq : (hex x).choose = v := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) (hex x).choose_spec hxv
    simp only [h, hv_eq]
  have hsat_w : ∀ v : Fin (m + 1), (frags v).Satisfies (f (w v).1) := by
    intro v p hp
    have hl : (frags v).lits = ((decomp (w v).1).frags (w v).2).lits :=
      ProofFrag.lits_cast (hholes_eq v) ((decomp (w v).1).frags (w v).2)
    rw [hl] at hp
    exact hsat (w v).1 (hw.1 v).1 (w v).2 p hp
  have hacc : C.Accepts h :=
    C.treeFragMask_accepts T gate hroot frags (fun v => f (w v).1) hsat_w h hagrees
  refine ⟨h, hacc, ?_, ?_, ?_⟩
  · intro u v huv
    rw [← hmask_eq u, ← hmask_eq v]
    exact hdisj huv
  · intro x
    obtain ⟨v, hxv⟩ := hex x
    exact ⟨v, hmask_eq v ▸ hxv⟩
  · intro v x hxv
    exact hagrees v x (hmask_eq v ▸ hxv)

/-- Every legal labeling under `DNNF.fragmentRules` produces an `Assembly` whose truth table
is accepted by `C`, provided every donor mask satisfies the size lower bound. -/
theorem fragmentRules_fill [Fintype X] (C : DNNF Gate X) (decomp : A → C.TreeDecomp m)
    {s : Finset A} {f : A → X → Bool} {allowed : Finset (X → Bool)}
    (hsat : ∀ a ∈ s, (decomp a).Satisfies (f a))
    (hallow : ∀ h, C.Accepts h → h ∈ allowed)
    (hlarge : ∀ a ∈ s, ∀ i : Fin (m + 1), 2 * H * Fintype.card X < q * ((decomp a).mask i).card)
    {T : Tree m} {w : Fin (m + 1) → A × Fin (m + 1)}
    (hw : (C.fragmentRules decomp).Legal T s w) :
    ∃ h ∈ allowed, Assembly f (fun i a => (decomp a).mask i) s q H
      (Prod.fst ∘ w) (Prod.snd ∘ w) h := by
  obtain ⟨h, hacc, hdisj, hcover, hagrees⟩ := C.fragmentRules_accepts decomp hsat hw
  refine ⟨h, hallow h hacc, ?_⟩
  exact
    { values := fun v => (hw.1 v).1
      disjoint := hdisj
      cover := hcover
      agrees := hagrees
      large := fun v => hlarge (w v).1 (hw.1 v).1 (w v).2 }

/-- Local validity predicate for a rose tree of `(donor, occurrence)` pairs used to place
a `Carrier.History` onto a `Tree m`. -/
private def ValidDonorTree (C : DNNF Gate X) (decomp : A → C.TreeDecomp m) (s : Finset A) :
    RoseTree (A × Fin (m + 1)) → Prop
  | .node (a, i) cs =>
    a ∈ s ∧
    cs.map (fun c => (decomp c.val.1).decLabel c.val.2) =
      (childEdges (decomp a).T i).map (fun e => (decomp a).decLabel e.succ) ∧
    ∀ c ∈ cs, ValidDonorTree C decomp s c

private theorem ValidDonorTree.node_iff {C : DNNF Gate X} {decomp : A → C.TreeDecomp m}
    {s : Finset A} {p : A × Fin (m + 1)} {cs : List (RoseTree (A × Fin (m + 1)))} :
    ValidDonorTree C decomp s (.node p cs) ↔
      p.1 ∈ s ∧
      cs.map (fun c => (decomp c.val.1).decLabel c.val.2) =
        (childEdges (decomp p.1).T p.2).map (fun e => (decomp p.1).decLabel e.succ) ∧
      ∀ c ∈ cs, ValidDonorTree C decomp s c := by
  cases p; rw [ValidDonorTree]

private theorem ValidDonorTree.subtree {C : DNNF Gate X} {decomp : A → C.TreeDecomp m}
    {s : Finset A} {sub t : RoseTree (A × Fin (m + 1))}
    (ht : ValidDonorTree C decomp s t) (hsub : RoseTree.Subtree sub t) :
    ValidDonorTree C decomp s sub := by
  induction hsub with
  | refl => exact ht
  | child hc _ ih =>
    rw [ValidDonorTree.node_iff] at ht
    exact ih (ht.2.2 _ hc)

private theorem ValidDonorTree.child_ne_zero {C : DNNF Gate X} {decomp : A → C.TreeDecomp m}
    {s : Finset A} {p : A × Fin (m + 1)} {cs : List (RoseTree (A × Fin (m + 1)))}
    (ht : ValidDonorTree C decomp s (.node p cs)) {c : RoseTree (A × Fin (m + 1))}
    (hc : c ∈ cs) : c.val.2 ≠ 0 := by
  rw [ValidDonorTree.node_iff] at ht
  have hmem : (decomp c.val.1).decLabel c.val.2 ∈
      (childEdges (decomp p.1).T p.2).map (fun e => (decomp p.1).decLabel e.succ) := by
    rw [← ht.2.1]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  obtain ⟨e, _, heq⟩ := List.mem_map.mp hmem
  have hlt : (decomp p.1).T.subtreeSize e.succ < m + 1 :=
    (decomp p.1).T.subtreeSize_lt_root (Fin.succ_ne_zero e)
  have hm : 0 < m := Nat.zero_lt_of_lt e.isLt
  intro h0
  have hsz1 : ((decomp c.val.1).decLabel c.val.2).2.val = m := by
    simp [TreeDecomp.decLabel, h0, Tree.subtreeSize_root]
  have hsz2 : ((decomp p.1).decLabel e.succ).2.val < m := by
    simp only [TreeDecomp.decLabel]
    omega
  rw [heq] at hsz2
  omega

private theorem ValidDonorTree.nonroot_ne_zero {C : DNNF Gate X} {decomp : A → C.TreeDecomp m}
    {s : Finset A} {sub t : RoseTree (A × Fin (m + 1))}
    (ht : ValidDonorTree C decomp s t) (hprop : RoseTree.ProperSubtree sub t) :
    sub.val.2 ≠ 0 := by
  cases t with
  | node p cs =>
    obtain ⟨c, hc, hsub⟩ := hprop
    have hc0 : c.val.2 ≠ 0 := ValidDonorTree.child_ne_zero ht hc
    have hvc : ValidDonorTree C decomp s c := (ValidDonorTree.node_iff.mp ht).2.2 c hc
    clear ht hc p cs
    induction hsub with
    | refl => exact hc0
    | child hc' _ ih =>
      exact ih (ValidDonorTree.child_ne_zero hvc hc') ((ValidDonorTree.node_iff.mp hvc).2.2 _ hc')

private theorem expansion_to_forest (C : DNNF Gate X) (decomp : A → C.TreeDecomp m)
    (s : Finset A) :
    ∀ (n : ℕ) (gs : List (DecLabel Gate m)) (u : List A),
      (C.carrier decomp).mass gs = n →
      (C.carrier decomp).Expansion s gs u →
      ∃ cs : List (RoseTree (A × Fin (m + 1))),
        RoseTree.sizeList cs = n ∧
        (RoseTree.preorderList cs).map Prod.fst = u ∧
        cs.map (fun c => (decomp c.val.1).decLabel c.val.2) = gs ∧
        ∀ c ∈ cs, ValidDonorTree C decomp s c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro gs u hn hexp
    cases hexp with
    | nil =>
      exact ⟨[], by simp [RoseTree.sizeList, Carrier.mass] at hn ⊢; exact hn, rfl, rfl,
        fun _ h => by cases h⟩
    | @step a g gs' u' ha hg hexp' =>
      have hv := C.carrier_valid decomp s
      obtain ⟨hleft, hright⟩ := hexp'.split hv
      have hmass_cons : (C.carrier decomp).mass (g :: gs') =
          (C.carrier decomp).size g + (C.carrier decomp).mass gs' := rfl
      have hch_mass : (C.carrier decomp).mass ((C.carrier decomp).children a g) < n := by
        have hstep := hv.child_size a ha g hg
        rw [hmass_cons] at hn
        omega
      have hgs'_mass : (C.carrier decomp).mass gs' < n := by
        have hpos : 0 < (C.carrier decomp).size g := by simp [carrier]
        rw [hmass_cons] at hn
        omega
      obtain ⟨cs_ch, hsz_ch, hpre_ch, hlab_ch, hval_ch⟩ :=
        ih _ hch_mass _ _ rfl hleft
      obtain ⟨cs_rest, hsz_rest, hpre_rest, hlab_rest, hval_rest⟩ :=
        ih _ hgs'_mass _ _ rfl hright
      have hex_occ : ∃ v : Fin (m + 1), (decomp a).decLabel v = g := by
        simpa [carrier] using hg
      let i : Fin (m + 1) := hex_occ.choose
      have hi : (decomp a).decLabel i = g := hex_occ.choose_spec
      have hch_eq : (C.carrier decomp).children a g =
          (childEdges (decomp a).T i).map (fun e => (decomp a).decLabel e.succ) := by
        simp only [carrier, dite_eq_left hex_occ, i]
      let node : RoseTree (A × Fin (m + 1)) := .node (a, i) cs_ch
      have hnode_valid : ValidDonorTree C decomp s node :=
        ValidDonorTree.node_iff.mpr ⟨ha, hlab_ch.trans hch_eq, hval_ch⟩
      refine ⟨node :: cs_rest, ?_, ?_, ?_, ?_⟩
      · rw [RoseTree.sizeList_cons, RoseTree.size_node, hsz_ch, hsz_rest]
        have hcsz := hv.child_size a ha g hg
        rw [hmass_cons] at hn
        omega
      · rw [RoseTree.preorderList_cons, RoseTree.preorder_node, List.map_append,
          List.map_cons, hpre_ch, hpre_rest, List.cons_append, List.take_append_drop]
      · rw [List.map_cons, hlab_rest]
        congr 1
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hnode_valid
        · exact hval_rest c hc'

/-- Placement of every `DNNF.carrier` history into a preorder `Tree m` and legal labeling
under `DNNF.fragmentRules`, ready for `FragmentRules.history_bound`. -/
theorem carrier_place (C : DNNF Gate X) (decomp : A → C.TreeDecomp m) (s : Finset A) :
    ∀ u, (C.carrier decomp).History s u →
      ∃ (T : Tree m) (w : Fin (m + 1) → A × Fin (m + 1)),
        (C.fragmentRules decomp).Legal T s w ∧ List.ofFn (Prod.fst ∘ w) = u := by
  intro u hhist
  cases hhist with
  | @root a u' ha hexp =>
    have hv := C.carrier_valid decomp s
    have hmass : (C.carrier decomp).mass ((C.carrier decomp).root a) = m := by
      have := hv.root_size a ha
      omega
    obtain ⟨cs, hsz, hpre, hlab, hval⟩ := expansion_to_forest C decomp s m _ u' hmass hexp
    let rt : RoseTree (A × Fin (m + 1)) := .node (a, 0) cs
    have hrt_size : rt.size = m + 1 := by
      rw [RoseTree.size_node, hsz]; omega
    have hrt_valid : ValidDonorTree C decomp s rt :=
      ValidDonorTree.node_iff.mpr ⟨ha, hlab, hval⟩
    let T := rt.toTree hrt_size
    let w := rt.toFun hrt_size
    refine ⟨T, w, ?_, ?_⟩
    · constructor
      · intro v
        obtain ⟨sub, h0, hgt, hval_v, hch_v⟩ := rt.toTree_spec hrt_size v
        have hsub_valid : ValidDonorTree C decomp s sub := by
          by_cases hv0 : v = 0
          · rw [h0 hv0]; exact hrt_valid
          · exact hrt_valid.subtree (hgt hv0).toSubtree
        have hsub_mem : sub.val.1 ∈ s := by
          cases sub with
          | node p _ => exact (ValidDonorTree.node_iff.mp hsub_valid).1
        have hsub_len : sub.children.length = (childEdges (decomp sub.val.1).T sub.val.2).length := by
          cases sub with
          | node p cs' =>
            have h := congrArg List.length (ValidDonorTree.node_iff.mp hsub_valid).2.1
            simpa [RoseTree.children, RoseTree.val] using h
        refine ⟨by simp only [w, hval_v]; exact hsub_mem, ?_, ?_⟩
        · constructor
          · intro hv0
            rw [hv0]
            change (rt.toFun hrt_size 0).2 = 0
            rw [rt.toFun_zero hrt_size]
            rfl
          · intro hw0
            by_contra hv0
            have hne := ValidDonorTree.nonroot_ne_zero hrt_valid (hgt hv0)
            rw [← hval_v] at hne
            exact hne hw0
        · have hlen1 := congrArg List.length hch_v
          simp only [List.length_map] at hlen1
          simp only [T, w, hlen1, hval_v, hsub_len]
      · intro e
        let v := T.parent e
        obtain ⟨sub, h0, hgt, hval_v, hch_v⟩ := rt.toTree_spec hrt_size v
        have hsub_valid : ValidDonorTree C decomp s sub := by
          by_cases hv0 : v = 0
          · rw [h0 hv0]; exact hrt_valid
          · exact hrt_valid.subtree (hgt hv0).toSubtree
        have hsub_labs :
            sub.children.map (fun c => (decomp c.val.1).decLabel c.val.2) =
              (childEdges (decomp sub.val.1).T sub.val.2).map
                (fun e' => (decomp sub.val.1).decLabel e'.succ) := by
          cases sub with
          | node p cs' => exact (ValidDonorTree.node_iff.mp hsub_valid).2.1
        have hsub_gates :
            sub.children.map (fun c => (decomp c.val.1).gate c.val.2) =
              (childEdges (decomp sub.val.1).T sub.val.2).map
                (fun e' => (decomp sub.val.1).gate e'.succ) := by
          have := congrArg (List.map Prod.fst) hsub_labs
          simpa [List.map_map, Function.comp_def, TreeDecomp.decLabel] using this
        have he_mem : e ∈ childEdges T v := (mem_childEdges T).mpr rfl
        let k := edgePos T e
        have hk_lt : k < (childEdges T v).length := List.idxOf_lt_length_of_mem he_mem
        have he_at : (childEdges T v)[k] = e := List.getElem_idxOf hk_lt
        have hgate_eq :
            ((childEdges (decomp (w v).1).T (w v).2).map fun e' => (decomp (w v).1).gate e'.succ) =
              (childEdges T v).map (fun e' => (decomp (w e'.succ).1).gate (w e'.succ).2) := by
          simp only [w, hval_v, ← hsub_gates]
          have := congrArg (List.map fun p : A × Fin (m + 1) => (decomp p.1).gate p.2) hch_v
          simpa [List.map_map, Function.comp_def] using this.symm
        change ((childEdges (decomp (w v).1).T (w v).2).map fun e' => (decomp (w v).1).gate e'.succ)[k]? =
          some ((decomp (w e.succ).1).gate (w e.succ).2)
        rw [hgate_eq, List.getElem?_map, List.getElem?_eq_getElem hk_lt, he_at]
        rfl
    · rw [← List.map_ofFn, rt.ofFn_toFun hrt_size]
      simp [rt, RoseTree.preorder_node, hpre]

/-- End-to-end history bound for DNNF proof-tree splicing, plugging `DNNF.carrier`,
`DNNF.fragmentRules`, `DNNF.carrier_valid`, `DNNF.carrier_place`, and `DNNF.fragmentRules_fill`
directly into `FragmentRules.history_bound`. -/
theorem history_bound [Fintype Gate] [Fintype X] (C : DNNF Gate X)
    (decomp : A → C.TreeDecomp m) (s : Finset A) (f : A → X → Bool)
    (allowed : Finset (X → Bool)) (l : ℕ) (hH : 1 ≤ H)
    (hc : Clean f (fun i a => (decomp a).mask i) q s)
    (hsat : ∀ a ∈ s, (decomp a).Satisfies (f a))
    (hallow : ∀ h, C.Accepts h → h ∈ allowed)
    (hlarge : ∀ a ∈ s, ∀ i : Fin (m + 1), 2 * H * Fintype.card X < q * ((decomp a).mask i).card) :
    (s.card - Fintype.card (DecLabel Gate m) * l) * l ^ m ≤ (m + 1) ^ m *
      (allowed.card * (s.card * (m + 1)) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
  simpa only [Fintype.card_fin] using
    (C.fragmentRules decomp).history_bound (C.carrier decomp) s allowed l hH hc
      (C.carrier_valid decomp s)
      (C.carrier_place decomp s)
      (fun _ _ hw => C.fragmentRules_fill decomp hsat hallow hlarge hw)

#check cutProofTree
#check treeFragMask_card_ge
#check treeFragMask_card_le
#check treeFragMask_card_bounds
#check treeFrag_count_bounds
#check fragmentRules
#check fragmentRules_accepts
#check fragmentRules_fill
#check carrier_valid
#check carrier_place
#check history_bound
#print axioms cutProofTree
#print axioms treeFragMask_card_bounds
#print axioms treeFrag_count_bounds
#print axioms fragmentRules_accepts
#print axioms history_bound

end DNNF
end
end AdaptiveMCSP
