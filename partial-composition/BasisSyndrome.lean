module

public import BasisPermutation
import all PadTree

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Rows
open LocalRead Signal ParityPrice RecoveryBound Finset
open scoped Classical
variable {N : ℕ} {v : Valid N} (R : Rows v)

/-- H' = RH with the original order of the columns. -/
def syndrome (z : Group N → Bool) := R.permutation (reader N z)

def wordSupport (g : Mask (labels N)) :=
  univ.filter fun j : Group N => g.val (R.mix (column N j)).val = -1

def pull (g : Mask (labels N)) : Mask (labels N) where
  val x := g.val (R.mix x).val
  zero := by rw [R.mix_zero,g.zero]
  add x y := by rw [R.linear,g.add]
  trunc x := by rw [R.reduce]

lemma no_collapse (g : Mask (labels N)) (h : ∃ x, g.val x ≠ 1) :
    ∃ x, (R.pull g).val x ≠ 1 := by
  obtain ⟨x,hx⟩ := h
  let y := x % 2^labels N
  refine ⟨R.restore y,?_⟩
  change g.val (R.mix (R.restore y)).val ≠ 1
  rw [R.mix_restore y (Nat.mod_lt _ (by positivity)),show g.val y = g.val x from g.trunc x]
  exact hx

theorem distance (large : 16 ≤ depth N) (g : Mask (labels N)) (h : ∃ x, g.val x ≠ 1) :
    ParityPrice.dist N ≤ (R.wordSupport g).card := active_distance large (R.pull g) (R.no_collapse g h)

lemma support_eq (i : Fin (labels N)) :
    R.wordSupport (ParityPrice.single i.val i.isLt) = active N (R.row i) := by
  ext j
  norm_num [wordSupport,active,ParityPrice.single,R.coordinate]

lemma local_minimum {l : List ℕ} (room : inputs N l < 2^labels N) :
    (∀ g, readsBit N l g → price v l ≤ (R.wordSupport g).card) ∧
    ∃ g, readsAll N l g ∧ (R.wordSupport g).card = price v l := by
  have hi := index_lt room
  constructor
  · intro g h
    apply local_lower v room (g:=R.pull g)
    apply (leading_iff _).mp
    intro x hx
    change g.val (R.mix x).val = _
    rw [(leading_iff _).mpr h _ (R.low_image hx),R.triangular hi hx]
  · refine ⟨ParityPrice.single _ hi,?_,?_⟩
    · intro b s a
      simp only [ParityPrice.single,node_bit]
    exact (congrArg card (R.support_eq ⟨_,hi⟩)).trans (R.minimum _ room)

/-- Inverting the label before the old directory lookup transports the
    entire ordered pattern list. No permutation of the rank is necessary. -/
def pattern (s : Label N) : Fin (2^(groups N-labels N)) ≃ {z // R.syndrome z = s} :=
  (selectPattern (reader N) (R.permutation.symm s) (v.count _) v.le).trans
    (Equiv.subtypeEquiv (Equiv.refl _) fun _ => R.permutation.eq_symm_apply)

lemma lookup (s : Label N) (r : Fin (2^(groups N-labels N))) (j : Group N) :
    (R.pattern s r).val j = halfBit v j (R.restore s.val) r.val := by
  rw [halfBit,restore,Fin.ofNat_val_eq_self s,Fin.ofNat_val_eq_self (R.permutation.symm s),
    Fin.ofNat_val_eq_self r]
  rfl

lemma read_pattern {x : ℕ} (hx : x < 2^labels N) (r : ℕ) :
    (R.syndrome (fun j => halfBit v j (R.restore x) r)).val = x := by
  change (R.mix (reader N _).val).val = x
  have hr : R.restore x < 2^labels N := (R.permutation.symm (Fin.ofNat _ x)).isLt
  rw [RecoveryBound.syndrome v _ _ hr,R.mix_restore x hx]

lemma hom (a b : Group N → Bool) :
    (R.syndrome (fun j => a j ^^ b j)).val = (R.syndrome a).val ^^^ (R.syndrome b).val := by
  change (R.mix (reader N (fun j => a j ^^ b j)).val).val = _
  rw [reader_add,R.linear]
  rfl

lemma signal (i : Fin (labels N)) (a b : Group N → Bool)
    (agree : ∀ j ∈ active N (R.row i), a j = b j) :
    (R.syndrome a).val.testBit i.val = (R.syndrome b).val.testBit i.val := by
  have same : (R.row i).val (reader N a).val = (R.row i).val (reader N b).val := by
    rw [column_product,column_product]
    apply prod_congr rfl
    intro j hj
    by_cases h : (R.row i).val (column N j) = -1
    · rw [agree j (mem_filter.mpr ⟨hj,h⟩)]
    simp [(R.row i).sign _ h]
  exact (R.coordinate (reader N a).val i).trans
    ((congrArg (fun t : ℝ => decide (t = -1)) same).trans (R.coordinate (reader N b).val i).symm)

end PartialComposition.Secret.Linear.RowBasis.Rows
