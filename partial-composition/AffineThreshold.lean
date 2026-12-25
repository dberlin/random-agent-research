module
public import AffineRecord

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead
open Finset
open scoped Classical
noncomputable section
variable {N d : ℕ} {large : 16 ≤ depth N}

/-- A fixed set of at most `d` positions recovers the color. -/
def Recovers (large : 16 ≤ depth N) (d : ℕ) :=
  ∃ S : Finset (Position N), S.card ≤ d ∧ AffineColorPredictor (record large) (seed N) S

private theorem read_positions (large : 16 ≤ depth N) (S : Finset (Position N))
    (f : (Position N → ℕ) → Bool) : Probes large S.card
      (fun i => f (fun j => if j ∈ S then address large i j else 0)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using Probes.stop (large:=large) (f (fun _ => 0)) 0
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj]
    let next (a : ℕ) (i : Index N) := f (fun k => if k = j then a else
      if k ∈ S then address large i k else 0)
    have h : ∀ a, Probes large S.card (next a) := fun a =>
      ih (fun x => f (fun k => if k = j then a else x k))
    have e (i : Index N) : (fun k => if k ∈ insert j S then address large i k else 0) =
        (fun k => if k = j then address large i j else if k ∈ S then address large i k else 0) := by
      funext k; by_cases eq : k = j <;> simp [eq]
    simp_rw [e]
    exact Probes.inspect j next h

theorem Recovers.exact (h : Recovers large d) :
    ∃ t ≤ d, Probes large t (fun i => (emitTerm N large i).1) := by
  obtain ⟨S,le,f,hf,_⟩ := h
  refine ⟨S.card,le,?_⟩
  let g := fun p : Position N → ℕ => f (fun j => p j.val)
  have e : (fun i => (emitTerm N large i).1) =
      (fun i => g (fun j => if j ∈ S then address large i j else 0)) := by
    funext i
    obtain ⟨x,rfl⟩ := (bitIndex N (plan N)).surjective i
    rw [record_color, ← hf x]
    apply congrArg f
    funext j
    exact (ite_eq_left (show j.val ∈ S from j.property)).symm
  rw [e]
  exact read_positions large S g

private theorem translate (u : Input N) :
    ∃ e : Equiv.Perm (Index N), ∀ x : Input N,
      e (bitIndex N (plan N) x) = bitIndex N (plan N) (fun i => x i ^^ u i) := by
  let f (x : Input N) (i) := x i ^^ u i
  have inv : Function.Involutive f := by
    intro x; funext i; simp [f]
  let b := bitIndex N (plan N)
  exact ⟨b.symm.trans ((Equiv.mk f f inv inv).trans b), fun x =>
    congrArg (fun y => b (f y)) (b.symm_apply_apply x)⟩

private theorem swap_positions (no : ¬ Recovers large d) (S : Finset (Position N))
    (size : S.card ≤ d) : ∃ e : Equiv.Perm (Index N), ∀ i,
      (emitTerm N large (e i)).1 = !(emitTerm N large i).1 ∧
      ∀ j ∈ S, address large (e i) j = address large i j := by
  rcases projection_dichotomy large ↑S with ⟨u,flip,eq⟩ | good
  · obtain ⟨e,he⟩ := translate u
    refine ⟨e, ?_⟩
    intro i
    obtain ⟨x,rfl⟩ := (bitIndex N (plan N)).surjective i
    rw [he,record_color,record_color]
    exact ⟨by simp [flip], eq x⟩
  · exact (no ⟨S,size,good⟩).elim

/-- Equal fiber counts up to the actual recovery threshold, even for
    prescriptions of probability zero. -/
theorem unrecovered_balance (no : ¬ Recovers large d) (S : Finset (Position N))
    (size : S.card ≤ d) (z : Position N → ℕ) :
    Nat.card {i : Index N // (emitTerm N large i).1 = false ∧
      ∀ j ∈ S, address large i j = z j} =
    Nat.card {i : Index N // (emitTerm N large i).1 = true ∧
      ∀ j ∈ S, address large i j = z j} := by
  obtain ⟨e,he⟩ := swap_positions no S size
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e fun i => and_congr ?_ ?_
  · rw [(he i).1]; cases (emitTerm N large i).1 <;> decide
  · exact forall_congr' fun j => forall_congr' fun hj => by rw [(he i).2 j hj]

theorem unrecovered_orthogonal {R : Type} (no : ¬ Recovers large d)
    (pos : R → Position N) (read : R → ℕ → ℝ) {p : Index N → ℝ}
    (deg : Deg (fun r i => read r (address large i (pos r))) d p) :
    ∑ i, sgn (emitTerm N large i).1 * p i = 0 := by
  refine local_orthogonal (D:=d+1) (fun i => (emitTerm N large i).1) _ ?_ deg (by omega)
  intro S size
  obtain ⟨e,he⟩ := swap_positions no (S.image pos) (card_image_le.trans (Nat.le_of_lt_succ size))
  exact ⟨e, fun i => ⟨(he i).1, fun r hr =>
    congrArg (read r) ((he i).2 _ (mem_image_of_mem pos hr))⟩⟩

/-- Either one fixed projection computes the answer exactly or no adaptive
    tree of this budget has even a nonzero bias on uniform indices. -/
theorem exact_or_balanced (large : 16 ≤ depth N) (d : ℕ) :
    (Recovers large d ∧ ∃ t ≤ d, Probes large t (fun i => (emitTerm N large i).1)) ∨
    (¬ Recovers large d ∧ ∀ f : Index N → Bool, Probes large d f →
      2 * #{i | (emitTerm N large i).1 = f i} = termCount N (plan N)) := by
  by_cases h : Recovers large d
  · exact .inl ⟨h,h.exact⟩
  refine .inr ⟨h,?_⟩
  intro f tree
  have ortho := unrecovered_orthogonal h (Prod.fst : Position N × ℕ → Position N)
    (fun r a => if a = r.2 then 1 else 0) tree.degree
  exact balance_of_orthogonal large f ortho

theorem sign_recovers {R : Type} (pos : R → Position N) (read : R → ℕ → ℝ)
    {p : Index N → ℝ} (deg : Deg (fun r i => read r (address large i (pos r))) d p)
    (predict : ∀ i, 0 < sgn (emitTerm N large i).1 * p i) : Recovers large d := by
  by_contra no
  have : Nonempty (Index N) := Fin.pos_iff_nonempty.mp (by rw [termCount_dyadic]; positivity)
  exact (sum_pos (fun i _ => predict i) univ_nonempty).ne' (unrecovered_orthogonal no pos read deg)

/-- The same threshold for arbitrary sign witnesses and exact indicator polynomials. -/
theorem degree_iff (large : 16 ≤ depth N) (d : ℕ) :
    Recovers large d ↔ Deg (indicator large) d (fun i => sgn (emitTerm N large i).1) := by
  constructor
  · intro h
    obtain ⟨t,ht,tree⟩ := h.exact
    exact tree.degree.mono ht
  · intro deg
    refine sign_recovers (Prod.fst : Position N × ℕ → Position N)
      (fun r a => if a = r.2 then 1 else 0) deg ?_
    intro i; cases (emitTerm N large i).1 <;> norm_num [sgn]

theorem recovery_range (large : 16 ≤ depth N) :
    Recovers large (groups N ^ (plan N).length) ∧ ∀ d, Recovers large d → threshold N ≤ d := by
  constructor
  · refine ⟨univ, by simp [Position], ?_⟩
    apply affine_zero_leaf_predictor _ _ _ (record_affine large)
    intro x hx
    have e := record_injective large (funext fun j => hx j (mem_univ j))
    exact congrFun e _
  · intro d h
    have deg := (degree_iff large d).mp h
    refine address_degree large (Prod.fst : Position N × ℕ → Position N)
      (fun r a => if a = r.2 then 1 else 0) deg ?_
    intro i; cases (emitTerm N large i).1 <;> norm_num [sgn]

#check Recovers.exact
#print axioms Recovers.exact
#check unrecovered_balance
#print axioms unrecovered_balance
#check unrecovered_orthogonal
#print axioms unrecovered_orthogonal
#check exact_or_balanced
#print axioms exact_or_balanced
#check recovery_range
#print axioms recovery_range
#check sign_recovers
#print axioms sign_recovers
#check degree_iff
#print axioms degree_iff
end
end PartialComposition.Secret.Linear.LocalRead
