module
public import HalfParity

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section

/-- The parity restriction of the singleton rails forces sign degree at least
    half the number of groups, with no margin assumption. -/
theorem seed_sign {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) (t : ℕ) :
    ∃ f : Promise (Cube (Group N × Bool)), Nonempty (Rails v [t] f) ∧
      groups N ≤ 2 * sdeg (ordinary _) f := by
  obtain ⟨D,J,c,f,_,size,rails,flip,legal⟩ := ParityPrice.parity_seed large v t
  refine ⟨f,rails,?_⟩
  rw [← size]
  apply Nat.mul_le_mul_left
  unfold sdeg
  apply le_csInf
  · refine ⟨_,label f,exactDegree _ _,?_⟩
    intro x b h
    rw [(label_ne h).1,← sq,sgn_sq]; norm_num
  rintro d ⟨p,deg,sign⟩
  by_contra! small
  let sample (y : Cube ↥J) := ParityPrice.sheet D (fun j => if h : j ∈ J then y ⟨j,h⟩ else false)
  let x := fun i y => (ordinary (Group N × Bool)).coord i (sample y)
  have pull := deg.subst sample (y:=x) (fun i => Deg.var i)
  rw [mul_one] at pull
  have pos (y : Cube ↥J) : 0 < sgn (c y) * p (sample y) := sign _ _ (legal y)
  apply (sum_pos (fun y _ => pos y) univ_nonempty).ne'
  refine local_orthogonal c x ?_ pull small
  intro S thin
  -- Both wires of a group read the same free bit, so a small set of
  -- wires always misses a free group entirely.
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image Prod.fst).card < J.card from card_image_le.trans_lt thin)
  let k : ↥J := ⟨i,hi⟩
  let toggle (y : Cube ↥J) : Cube ↥J := fun j => if j = k then !(y j) else y j
  have inv : Function.Involutive toggle := by
    intro y; funext j; by_cases h : j = k <;> simp [toggle,h]
  refine ⟨⟨toggle,toggle,inv,inv⟩,fun y => ⟨flip y k,?_⟩⟩
  rintro ⟨j,b⟩ hj
  have ne : j ≠ i := fun h => out (h ▸ mem_image_of_mem Prod.fst hj)
  change sgn (sample (toggle y) (j,b)) = sgn (sample y (j,b))
  by_cases mem : j ∈ J
  · have diff : (⟨j,mem⟩ : ↥J) ≠ k := fun h => ne (congrArg Subtype.val h)
    simp [sample,ParityPrice.sheet,mem,toggle,diff]
  · simp [sample,ParityPrice.sheet,mem]

#check seed_sign
#print axioms seed_sign
end
end PartialComposition.Secret.Linear.Slot
