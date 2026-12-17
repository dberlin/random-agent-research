module
public import StackCode
public import Printable
public import Runtime

@[expose] public section
namespace Adjacent.StackCode
open Machine Adjacent.Runtime

private theorem clk_le {n m : ℕ} (e : ℕ) (h : n ≤ m) : clock e n ≤ clock e m :=
  Nat.pow_le_pow_left (Nat.add_le_add_right h 2) e

private def Rename (g : Frames → Frames) :=
  (∀ i : ℕ, ∃ j : ℕ, ∀ r, (g r)[i]?.getD [] = r[j]?.getD []) ∧
  ∀ r, (store (g r)).length ≤ (store r).length

private def liftEnv (g : Frames → Frames) : Frames → Frames
  | [] => []
  | x :: r => x :: g r

private theorem liftRename {g} (hg : Rename g) : Rename (liftEnv g) := by
  constructor
  · rintro (_|i)
    · exact ⟨0,fun r => by cases r <;> rfl⟩
    obtain ⟨j,hj⟩ := hg.1 i
    exact ⟨j+1,fun r => by cases r with
      | nil => rfl
      | cons x r => exact hj r⟩
  · rintro (_|⟨x,r⟩)
    · exact le_rfl
    simp only [liftEnv,length_store_cons]; exact Nat.add_le_add_left (hg.2 r) _

private theorem reindex {f} (hf : Fast f) {g} (hg : Rename g) : Fast (fun r => f (g r)) := by
  induction hf generalizing g with
  | const w => exact .const w
  | get i =>
    obtain ⟨j,hj⟩ := hg.1 i
    simp_rw [hj]; exact .get j
  | append _ _ a b => exact .append (a hg) (b hg)
  | tail _ a => exact .tail (a hg)
  | size _ a => exact .size (a hg)
  | empty _ _ _ a b c => exact .empty (a hg) (b hg) (c hg)
  | bit _ _ _ a b c => exact .bit (a hg) (b hg) (c hg)
  | bind _ _ a b => exact .bind (a hg) (b (liftRename hg))
  | emit _ _ a b => exact .emit (a hg) (b (liftRename hg))
  | loop _ _ _ h b a f =>
    obtain ⟨e,he⟩ := h
    exact .loop (b hg) (a hg) (f (liftRename hg)) ⟨e,fun r i hi =>
      (he (g r) i hi).trans (clk_le _ (hg.2 r))⟩

theorem Fast.weaken {f} (hf : Fast f) : Fast (fun r => f r.tail) := by
  apply reindex hf (g := List.tail)
  refine ⟨fun i => ⟨i+1,fun r => by cases r <;> rfl⟩,?_⟩
  intro r
  cases r with
  | nil => exact le_rfl
  | cons x r => simp [length_store_cons]

private theorem stored (r : Frames) (i : ℕ) : (r[i]?.getD []).length ≤ (store r).length := by
  induction r generalizing i with
  | nil => simp
  | cons x r ih =>
    cases i with
    | zero => simp [length_store_cons]; omega
    | succ j => exact (ih j).trans (by rw [length_store_cons]; omega)

private theorem clk_poly (e : ℕ) : PolyLength (clock e) := ⟨e,fun _ => le_rfl⟩

private theorem lifted (e d : ℕ) : PolyLength (fun n => clock d (2*clock e n+2+n)) :=
  poly_pow d (poly_add (poly_add (poly_add (poly_mul (poly_const 2) (clk_poly e))
    (poly_const 2)) poly_id) (poly_const 2))

private def Bounded (f : Fn) := ∃ e, ∀ r, (f r).length ≤ clock e (store r).length

private theorem plusBound {a b f : Fn} (ha : Bounded a) (hb : Bounded b)
    (h : ∀ r, (f r).length ≤ (a r).length + (b r).length) : Bounded f := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨d,hd⟩ := poly_add (clk_poly i) (clk_poly j)
  exact ⟨d,fun r => (h r).trans ((Nat.add_le_add (hi r) (hj r)).trans (hd _))⟩

theorem Fast.bound {f} (hf : Fast f) : ∃ e, ∀ r, (f r).length ≤ clock e (store r).length := by
  change Bounded f
  induction hf with
  | const w =>
    obtain ⟨e,he⟩ := poly_const w.length
    exact ⟨e,fun r => he _⟩
  | get i => exact ⟨1,fun r => (stored r i).trans (by simp [clock])⟩
  | append _ _ a b => exact plusBound a b (fun _ => by simp)
  | tail _ a =>
    obtain ⟨e,he⟩ := a
    exact ⟨e,fun r => by simp only [List.length_tail]; exact (Nat.sub_le ..).trans (he r)⟩
  | size _ a => simpa only [Bounded,unary,List.length_replicate] using a
  | empty _ _ _ _ b c => exact plusBound b c (fun r => by split <;> omega)
  | bit _ _ _ _ b c => exact plusBound b c (fun r => by split <;> omega)
  | bind _ _ a f =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := f
    obtain ⟨d,hd⟩ := lifted i j
    exact ⟨d,fun r => (hj _).trans ((clk_le j (by rw [length_store_cons]; have := hi r; omega)).trans (hd _))⟩
  | @emit b f _ _ hb hf =>
    obtain ⟨i,hi⟩ := hb
    obtain ⟨j,hj⟩ := hf
    obtain ⟨d,hd⟩ := poly_mul (clk_poly i) (lifted i j)
    refine ⟨d,fun r => le_trans ?_ (hd (store r).length)⟩
    let m := clock i (store r).length
    let k := clock j (2*m+2+(store r).length)
    have h (l : List ℕ) (hl : ∀ u ∈ l, u < m) :
        (l.flatMap fun u => f (unary u :: r)).length ≤ l.length*k := by
      induction l with
      | nil => simp
      | cons u l ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
        refine Nat.add_le_add ((hj _).trans (clk_le j ?_)) (ih fun v hv => hl v (by simp [hv]))
        rw [length_store_cons,unary,List.length_replicate]; have := hl u (by simp); omega
    apply (h (List.range (b r).length) fun u hu => (List.mem_range.mp hu).trans_le (hi r)).trans
    rw [List.length_range]; exact Nat.mul_le_mul_right _ (hi r)
  | loop _ _ _ h _ _ _ =>
    obtain ⟨e,he⟩ := h
    exact ⟨e,fun r => he r _ le_rfl⟩

abbrev NatFn (a : Frames → ℕ) := Fast (fun r => unary (a r))
namespace NatFn
variable {a b f : Frames → ℕ}

theorem const (n : ℕ) : NatFn (fun _ => n) := Fast.const _
theorem length {g} (h : Fast g) : NatFn (fun r => (g r).length) := Fast.size h
theorem weaken (ha : NatFn a) : NatFn (fun r => a r.tail) := Fast.weaken ha

theorem bound (ha : NatFn a) : ∃ e, ∀ r, a r ≤ clock e (store r).length := by
  simpa only [unary,List.length_replicate] using Fast.bound ha

theorem add (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => a r + b r) := by
  simpa only [NatFn,unary,List.replicate_add] using Fast.append ha hb

theorem sub (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => a r - b r) := by
  have eq (r : Frames) (i : ℕ) : (List.tail^[i] (unary (a r))) = unary (a r - i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,← Nat.sub_sub]
      cases a r - i <;> simp [unary,List.replicate_succ]
  obtain ⟨e,he⟩ := bound ha
  have h : Fast (fun r => List.tail^[ (unary (b r)).length ] (unary (a r))) := by
    apply Fast.loop (f := fun r => (r[0]?.getD []).tail) hb ha (Fast.tail (Fast.get 0))
    refine ⟨e,fun r i _ => ?_⟩
    change (List.tail^[i] (unary (a r))).length ≤ _
    rw [eq,unary,List.length_replicate]; exact (Nat.sub_le ..).trans (he r)
  simp_rw [eq,show ∀ n, (unary n).length = n from fun n => List.length_replicate] at h
  exact h

theorem min (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => Min.min (a r) (b r)) := by
  have eq : (fun r => Min.min (a r) (b r)) = (fun r => a r - (a r - b r)) := by funext; omega
  rw [eq]; exact sub ha (sub ha hb)

theorem sum (hb : NatFn b) (hf : NatFn f) :
    NatFn (fun r => ∑ i ∈ Finset.range (b r), f (unary i :: r)) := by
  have eq (r : Frames) (m : ℕ) :
      (List.range m).flatMap (fun i => unary (f (unary i :: r))) =
        unary (∑ i ∈ Finset.range m, f (unary i :: r)) := by
    induction m with
    | zero => simp [unary]
    | succ m ih =>
      rw [List.range_succ,List.flatMap_append,ih,Finset.sum_range_succ]
      simp [unary]
  have h := Fast.emit hb hf
  simp_rw [eq,show ∀ n, (unary n).length = n from fun n => List.length_replicate] at h
  exact h

theorem mul (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => a r * b r) := by
  simpa only [List.tail_cons,Finset.sum_const,Finset.card_range,smul_eq_mul] using sum ha (weaken hb)
end NatFn

#print axioms Fast.bound
#print axioms Fast.weaken
#print axioms NatFn.sub
#print axioms NatFn.mul
end Adjacent.StackCode
