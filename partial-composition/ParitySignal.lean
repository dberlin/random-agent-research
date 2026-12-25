module
public import ParityLocal
public import ParityCompressed
import all ParityCompatible
import all PadTree

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ}

theorem local_lower (v : Valid N) (room : inputs N l < 2^labels N)
    {g : Mask (labels N)} (h : readsBit N l g) : price v l ≤ (active N g).card := by
  apply Signal.minimum v l (point N l)
  rintro b c u w ⟨a,r,hu⟩ ⟨e,q,hw⟩ eq
  have label (x : Bool) (a r : ℕ) (z : Group N → Bool)
      (hz : ∀ j, z j = halfBit v j (node N l (point N l) x 0 a) r) :
      g.val (reader N z).val = if x then -1 else 1 := by
    rw [funext hz, RecoveryBound.syndrome v _ _ ((node_lt _ _ _ _ _).trans room), h]
  have same : g.val (reader N u).val = g.val (reader N w).val := by
    rw [column_product,column_product]
    apply prod_congr rfl
    intro j hj
    by_cases neg : g.val (column N j) = -1
    · rw [eq j (mem_filter.mpr ⟨hj,neg⟩)]
    · simp [g.sign _ neg]
  rw [label b a r u hu, label c e q w hw] at same
  cases b <;> cases c <;> first | rfl | norm_num at same

private theorem separate_fields (g : Mask (labels N)) (b : Bool) (s a : ℕ) :
    g.val (node N (t::l) (point N (t::l)) b s a) =
      slot (N:=N) t l g s * g.val (finish t l (first N) 0 a false) *
      (if b then half (N:=N) t l g else 1) := by
  simp only [node, point]
  simpa only [empty_field, g.zero, one_mul] using
    (factor_field (t:=t) (l:=l) (first N) g s a b)

theorem reads_cons (g : Mask (labels N)) : readsBit N (t::l) g ↔
    clean (N:=N) t l g ∧ half (N:=N) t l g = -1 := by
  constructor
  · exact fun h => ⟨h false,h true 0⟩
  · rintro ⟨low,bit⟩ b a
    rw [separate_fields,bit,low a,show slot (N:=N) t l g 0 = 1 from low 0,one_mul,one_mul]

theorem zero_slot {g : Mask (labels N)} (h : readsAll N (t::l) g) :
    readsBit N (t::l) g ∧ ∀ s, slot (N:=N) t l g s = 1 :=
  ⟨fun b a => h b 0 a,fun s => h false s 0⟩

/-- The affine-span test: an odd collection of unweighted minimizers
    annihilates every shared slot. Repeated masks are allowed. -/
def neutral (v : Valid N) (t : ℕ) (l : List ℕ) : Prop :=
  ∃ (S : Finset (Group N)) (f : Group N → Mask (labels N)), S.card % 2 = 1 ∧
    (∀ j ∈ S, readsBit N (t::l) (f j) ∧ (active N (f j)).card = price v (t::l)) ∧
    ∀ s, ∏ j ∈ S, slot (N:=N) t l (f j) s = 1

def amount (c e r : ℕ) := r*c + r%2*e

def menu (N c e : ℕ) : Price N := fun g d => d = amount c e (active N g).card

theorem compressed_eq (N t : ℕ) (l : List ℕ) (P : Price N) :
    compressed N t l P = menu N (base N t l P) (delta N t l P) := rfl

#check local_lower
#print axioms local_lower
#check reads_cons
#print axioms reads_cons
end
end PartialComposition.Secret.Linear.ParityPrice
