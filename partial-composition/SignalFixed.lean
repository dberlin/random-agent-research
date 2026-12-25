module
public import SignalPrice
public import SignalLive
public import SignalCost

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open Finset LocalRead

/-- With the shared slots fixed to zero, the minimum reading set has exactly
    the product of the local separation prices. -/
theorem fixed {N : ℕ} (large : 16 ≤ depth N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    (∃ S, Reads (valid large) l S ∧ S.card = cost (valid large) 0 l) ∧
      ∀ S, Reads (valid large) l S → cost (valid large) 0 l ≤ S.card := by
  induction l with
  | nil =>
    refine ⟨⟨{()}, ?_, card_singleton ()⟩, ?_⟩
    · intro b c g h hg hh agree
      exact (hg ()).symm.trans ((agree () (mem_singleton_self _)).trans (hh ()))
    · intro S read
      apply one_le_card.mpr
      by_contra empty
      exact Bool.false_ne_true (read false true (fun _ => false) (fun _ => true)
        (fun _ => rfl) (fun _ => rfl) (fun p hp => (empty ⟨p,hp⟩).elim))
  | cons t l ih =>
    obtain ⟨⟨S,read,size⟩,prev⟩ := ih fit.tail.1 chain.tail
    obtain ⟨J,count,stop⟩ := optimum (valid large) l (label_room large fit.tail.1 chain.tail)
    rw [cost, Nat.add_zero]
    refine ⟨⟨S ×ˢ J, ?_, ?_⟩, product_lower (valid large) t l _ _ prev (minimum (valid large) l)⟩
    · rintro b c g h ⟨x,hx,gx⟩ ⟨y,hy,hy'⟩ agree
      apply read b c x y hx hy
      intro p hp
      exact stop p _ _ _ _ (gx p) (hy' p) (fun j hj => agree (p,j) (mem_product.mpr ⟨hp,hj⟩))
    · exact (card_product S J).trans (congrArg₂ Nat.mul size count)

/-- Choose the final low fields to be zero so agreement of live bits gives
    agreement of complete addresses, not just of their target bits. -/
private theorem live_record {N : ℕ} (large : 16 ≤ depth N) (b : Bool)
    (g : Place N (plan N) → Bool) (hg : Live (valid large) (plan N) b g) :
    ∃ x : Input N, x (seed N) = b ∧ ∀ j, record large x j =
      node N (plan N) (position N (plan N) j) (g (position N (plan N) j)) 0 0 := by
  obtain ⟨c,color,keys⟩ := realize (valid large) (plan N) b g hg (fun _ => 0)
  obtain ⟨i,rfl⟩ := (unpack N (plan N)).surjective c
  obtain ⟨x,rfl⟩ := (bitIndex N (plan N)).surjective i
  refine ⟨x,(record_color large x).symm.trans color,fun j => ?_⟩
  exact ((materialize_spec (valid large) (plan N)
    (unpack N (plan N) (bitIndex N (plan N) x))).2 j).trans (keys _)

/-- Any predictor for the full records must also distinguish the restricted histories. -/
theorem lower {N d : ℕ} (large : 16 ≤ depth N) (h : Recovers large d) :
    cost (valid large) 0 (plan N) ≤ d := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  obtain ⟨S,size,f,hf,_⟩ := h
  let e := position N (plan N)
  refine ((fixed large (plan N) total.le chain).2 (S.map e.toEmbedding) ?_).trans
    ((card_map _).le.trans size)
  intro b c g k hg hk agree
  obtain ⟨x,bx,rx⟩ := live_record large b g hg
  obtain ⟨y,cy,ry⟩ := live_record large c k hk
  rw [← bx, ← cy, ← hf x, ← hf y]
  apply congrArg f
  funext j
  rw [rx, ry, agree (e j.val) (mem_map.mpr ⟨j.val,j.property,rfl⟩)]

#check fixed
#print axioms fixed
#check lower
#print axioms lower
end PartialComposition.Secret.Linear.Signal
