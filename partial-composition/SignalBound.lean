module
public import SignalCover
public import SignalFixed
public import SignalRatio

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead Finset
variable {N : ℕ}

theorem upper (large : 16 ≤ depth N) : Recovers large (cost (valid large) 4 (plan N)) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  obtain ⟨S,_,H,bound⟩ := cover large (valid large) (plan N) total.le chain
  let e := position N (plan N)
  refine ⟨S.map e.symm.toEmbedding, (card_map _).le.trans bound, ?_⟩
  apply affine_zero_leaf_predictor _ _ _ (record_affine large)
  intro x agree
  let z : Input N := fun _ => false
  let choice (y : Input N) := unpack N (plan N) (bitIndex N (plan N) y)
  refine (record_color large x).symm.trans (Eq.trans ?_ (record_color large z))
  apply H.read (choice x) (choice z)
  intro p hp
  have val (y : Input N) : record large y (e.symm p) = keyAt (valid large) (plan N) (choice y) p := by
    have h := (materialize_spec (valid large) (plan N) (choice y)).2 (e.symm p)
    rw [show position N (plan N) (e.symm p) = p from e.apply_symm_apply p] at h
    exact h
  exact congrArg (fun n : ℕ => n.testBit (RecoveryBound.target (plan N)))
    ((val x).symm.trans ((agree (e.symm p) (mem_map.mpr ⟨p,hp,rfl⟩)).trans (val z)))

/-- The full threshold lies between two explicit products. A single
    finite depth hypothesis bounds their ratio for any requested accuracy. -/
theorem sandwich (large : 16 ≤ depth N) :
    let D := cost (valid large) 0 (plan N)
    let U := cost (valid large) 4 (plan N)
    (∀ d, Recovers large d → D ≤ d) ∧ Recovers large U ∧
    (groups N - 16*(plan N).length) * U ≤ groups N * D ∧
    ∀ q : ℕ, q+1 ≤ depth N → q * U ≤ (q+1) * D :=
  ⟨fun _ => lower large, upper large, ratio large, close large⟩

#check upper
#print axioms upper
#check sandwich
#print axioms sandwich
end PartialComposition.Secret.Linear.Signal
