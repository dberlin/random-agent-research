module
public import CircuitPayload

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint
variable {n m : ℕ}

/- The costed output is a code for the dense circuit, not just a list of
   predicates from which a wiring or its dimensions must still be found.
   The first zero ends a numeral. Every matrix row then has known length,
   including when either side of the matrix has width zero. -/
private theorem numeral_inj {x y : List Bool} (e : numeral n x = numeral m y) : n = m ∧ x = y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,(List.cons.inj e).2⟩
    | succ m => simp [numeral,List.replicate_succ] at e
  | succ n ih =>
    cases m with
    | zero => simp [numeral,List.replicate_succ] at e
    | succ m =>
      rw [numeral,numeral,List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at e
      obtain ⟨eq,tail⟩ := ih (m:=m) (List.cons.inj e).2
      exact ⟨congrArg Nat.succ eq,tail⟩

private theorem fixed_split {x y a b : List Bool} (e : x ++ a = y ++ b) (h : x.length = y.length) :
    x = y ∧ a = b := by
  induction x generalizing y with
  | nil =>
    have len : y = [] := List.eq_nil_of_length_eq_zero h.symm
    subst y; exact ⟨rfl,e⟩
  | cons i x ih =>
    cases y with
    | nil => simp at h
    | cons j y =>
      rw [List.cons_append,List.cons_append] at e
      obtain ⟨rfl,p⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := ih p (Nat.succ.inj h)
      exact ⟨rfl,rfl⟩

private theorem matrix_inj (f g : Fin m → Fin n → Bool) (a b : List Bool)
    (h : (List.ofFn (fun j => List.ofFn (f j))).flatten ++ a =
      (List.ofFn (fun j => List.ofFn (g j))).flatten ++ b) : f = g ∧ a = b := by
  induction m with
  | zero => exact ⟨by funext i; exact Fin.elim0 i,h⟩
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons,
      List.append_assoc,List.append_assoc] at h
    obtain ⟨first,rest⟩ := fixed_split h (by simp)
    obtain ⟨e,t⟩ := ih (fun i => f i.succ) (fun i => g i.succ) rest
    refine ⟨?_,t⟩
    funext i
    cases i using Fin.cases with
    | zero => exact List.ofFn_injective first
    | succ i => exact congrFun e i

/-- With just the original input width known the serialized output
    determines every layer, gate type, adjacency bit and both ports. -/
theorem payload_injective (n : ℕ) : Function.Injective (@payload n) := by
  intro x y
  induction x with
  | ports lo hi =>
    cases y with
    | ports u v =>
      intro e
      rw [payload,payload] at e
      obtain ⟨a,eq⟩ := numeral_inj (List.cons.inj e).2
      have b := (numeral_inj eq).1
      rw [Fin.ext a,Fin.ext b]
    | layer => simp [payload]
  | @layer n m tag mat tail ih =>
    cases y with
    | ports => simp [payload]
    | layer flag other rest =>
      intro e
      rw [payload,payload] at e
      obtain ⟨rfl,body⟩ := List.cons.inj (List.cons.inj e).2
      obtain ⟨arity,bits⟩ := numeral_inj body
      cases arity
      obtain ⟨rows,more⟩ := matrix_inj (fun (j : Fin m) (i : Fin n) => mat[j.val][i.val])
        (fun j i => other[j.val][i.val]) (payload tail) (payload rest) bits
      have eq : mat = other := by
        apply Vector.ext
        intro j hj
        apply Vector.ext
        intro i hi
        exact congrFun (congrFun rows ⟨j,hj⟩) ⟨i,hi⟩
      rw [eq,ih more]

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
