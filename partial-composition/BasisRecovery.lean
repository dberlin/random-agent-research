module

public import BasisLive
public import SignalFixed

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Rows
open LocalRead Signal RecoveryBound Finset
open scoped Classical
variable {N : ℕ} {v : Valid N} (R : Rows v)

/-- Same binary indices, root color and place order as `LocalRead.record`. -/
def record (x : Input N) (j : Position N) : ℕ := R.key (plan N)
  (unpack N (plan N) (bitIndex N (plan N) x)) (position N (plan N) j)

def Recovers (d : ℕ) := ∃ S : Finset (Position N), S.card ≤ d ∧
  AffineColorPredictor R.record (seed N) S

lemma upper (large : 16 ≤ depth N) {d : ℕ} (h : cost v 0 (plan N) ≤ d) : R.Recovers d := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  obtain ⟨S,f,size,uses,add,reads⟩ := R.tree large (plan N) total.le chain
  let e := position N (plan N)
  let T := S.map e.symm.toEmbedding
  let lift := fun (z : ↥T → ℕ) p => if m : e.symm p ∈ T then
    (z ⟨e.symm p,m⟩).testBit (target (plan N)) else false
  have law (x y : ↥T → ℕ) : lift (fun j => x j ^^^ y j) = fun p => lift x p ^^ lift y p := by
    funext p
    unfold lift
    split <;> simp [Nat.testBit_xor]
  refine ⟨T,(card_map _).le.trans (size.le.trans h),fun z => f (lift z),?_,?_⟩
  · intro x
    refine Eq.trans (uses _ _ ?_) ((reads (unpack N (plan N) (bitIndex N (plan N) x))).trans
      (record_color large x))
    intro p hp
    have m : e.symm p ∈ T := mem_map.mpr ⟨p,hp,rfl⟩
    simp only [lift,dite_eq_left m,record,show position N (plan N) (e.symm p) = p from e.apply_symm_apply p]
  · intro x y z
    have step (a b : ↥T → ℕ) :
        f (lift (fun j => a j ^^^ b j)) = (f (lift a) ^^ f (lift b)) :=
      (congrArg f (law a b)).trans (add _ _)
    exact (step (fun j => R.record x j ^^^ R.record y j) (fun j => R.record z j)).trans
      (congrArg (fun v => v ^^ f (lift (fun j => R.record z j)))
        (step (fun j => R.record x j) (fun j => R.record y j)))

/-- Even an arbitrary, possibly nonlinear decision rule on this projection
    must spend the full old zero-slot product. -/
theorem lower (large : 16 ≤ depth N) (S : Finset (Position N))
    (determines : ∀ x y, (∀ j ∈ S, R.record x j = R.record y j) → x (seed N) = y (seed N)) :
    cost v 0 (plan N) ≤ S.card := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  let e := position N (plan N)
  have present (b : Bool) (g : Place N (plan N) → Bool) (hg : Live v (plan N) b g) :
      ∃ x : Input N, x (seed N) = b ∧ ∀ j, R.record x j =
        node N (plan N) (e j) (g (e j) ^^ R.shift (plan N) (e j)) 0 0 := by
    obtain ⟨c,color,keys⟩ := R.realize large (plan N) total.le chain b g hg (fun _ => 0)
    obtain ⟨i,rfl⟩ := (unpack N (plan N)).surjective c
    obtain ⟨x,rfl⟩ := (bitIndex N (plan N)).surjective i
    exact ⟨x,(record_color large x).symm.trans color,fun j => keys (e j)⟩
  have read : Reads v (plan N) (S.map e.toEmbedding) := by
    intro b c g k hg hk agree
    obtain ⟨x,bx,rx⟩ := present b g hg
    obtain ⟨y,cy,ry⟩ := present c k hk
    rw [← bx,← cy]
    apply determines
    intro j hj
    rw [rx,ry,agree (e j) (mem_map.mpr ⟨j,hj,rfl⟩)]
  exact ((fixed large (plan N) total.le chain).2 _ read).trans_eq (card_map _)

/-- The row-basis change forces equality in the product bound at every N
    in the theorem's range, with the same schedule and physical addresses. -/
theorem exact_recovery (large : 16 ≤ depth N) (d : ℕ) :
    R.Recovers d ↔ cost v 0 (plan N) ≤ d := by
  refine ⟨?_,R.upper large⟩
  rintro ⟨S,size,f,hf,_⟩
  refine (R.lower large S ?_).trans size
  intro x y same
  rw [← hf x,← hf y]
  exact congrArg f (funext fun j => same j.val j.property)

end PartialComposition.Secret.Linear.RowBasis.Rows

namespace PartialComposition.Secret.Linear.RowBasis
open Signal ParityPrice

/-- The same row choice achieves all local prices and the global product.
    This concerns the changed ordered records, not the old greedy records. -/
theorem term_basis {N : ℕ} (large : 16 ≤ depth N) :
    ∃ R : Rows (valid large),
      (∀ g : Mask (labels N), (∃ x, g.val x ≠ 1) →
        ParityPrice.dist N ≤ (R.wordSupport g).card) ∧
      (∀ l, inputs N l < 2^labels N →
        (∀ g, readsBit N l g → price (valid large) l ≤ (R.wordSupport g).card) ∧
        ∃ g, readsAll N l g ∧ (R.wordSupport g).card = price (valid large) l) ∧
      ∀ d, R.Recovers d ↔ cost (valid large) 0 (plan N) ≤ d :=
  let R := optimalRows (valid large)
  ⟨R,R.distance large,fun _ h => R.local_minimum h,R.exact_recovery large⟩

end PartialComposition.Secret.Linear.RowBasis
