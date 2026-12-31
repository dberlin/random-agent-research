module

public import TariffWeights
public import ParityProduct

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead Finset
variable {N t : ℕ} {l : List ℕ} {P : Price N} {p : Table N}

def start (N : ℕ) : Table N := fun u => if u = blank _ then 0 else 1

lemma start_rep (N : ℕ) : Represents N (start N) (leaf N) := by
  intro u d
  have eq : u = blank _ ↔ ∀ x, (decode u).val x = 1 := by
    rw [blank_iff]; exact forall_congr' fun _ => eq_comm
  rw [start]
  constructor
  · intro le
    split at le
    · exact ⟨0,Nat.zero_le _,Or.inr ⟨rfl,eq.mp ‹_›⟩⟩
    · exact ⟨1,WithTop.coe_le_coe.mp le,Or.inl rfl⟩
  · rintro ⟨c,le,h⟩
    rcases h with rfl | ⟨rfl,h⟩
    · split
      · exact WithTop.coe_le_coe.mpr (Nat.zero_le _)
      · exact WithTop.coe_le_coe.mpr le
    rw [ite_eq_left (eq.mpr h)]
    exact WithTop.coe_le_coe.mpr le

/-- Compute once per Hamming weight by keeping all zero entries in a bank.
    Inactive children may be dropped by the proved absorption lemma. -/
def advance (N : ℕ) (w : Bank N) (t : ℕ) (l : List ℕ) (p : Table N) : Table N :=
  let C := scatter N t l p
  fun u => row C (w u) (blank _)

theorem advance_rep (large : 16 ≤ depth N) (room : inputs N (t::l) < 2^labels N)
    (rep : Represents N p P) (total : ∀ f, ∃ d, P f d) :
    Represents N (advance N (bank N) t l p) (compressed N t l P) := by
  intro u d
  simp only [advance,bank_eq,active_iff rep]
  constructor
  · rintro ⟨F,h,le⟩
    exact ⟨_,(bill_le h).trans le,rfl⟩
  · rintro ⟨c,le,rfl⟩
    obtain ⟨F,h,e⟩ := attain large room total (decode u)
    exact ⟨F,h,e.le.trans le⟩

def output (N : ℕ) (p : Table N) := minimum fun u => if read u 0 then p u else ⊤

def run (N : ℕ) (w : Bank N) : List ℕ → Table N → Cost
  | [],p => output N p
  | t::l,p => run N w l (advance N w t l p)

theorem run_iff (large : 16 ≤ depth N) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) (rep : Represents N p P)
    (total : ∀ f, ∃ d, P f d) (d : ℕ) : run N (bank N) l p ≤ (d : Cost) ↔ evaluate N l P d := by
  induction l generalizing p P with
  | nil =>
    rw [run,output,minimum_le,evaluate]
    constructor
    · rintro ⟨u,h⟩
      split at h
      · rename_i yes
        obtain ⟨c,b,ok⟩ := (rep u d).mp h
        exact ⟨_,c,ok,b,(root u).mp yes⟩
      simp at h
    · rintro ⟨g,c,ok,b,h⟩
      refine ⟨encode g,?_⟩
      rw [ite_eq_left ((root _).mpr (by rw [roundtrip,h]))]
      exact (rep _ _).mpr ⟨c,b,by rw [roundtrip]; exact ok⟩
  | cons t l ih =>
    rw [run,evaluate]
    exact ih fit.tail.1 chain.tail (advance_rep large (label_room large fit chain) rep total)
      (fun _ => ⟨_,rfl⟩)

def answer (N : ℕ) := run N (bank N) (plan N) (start N)

theorem answer_iff (large : 16 ≤ depth N) (d : ℕ) :
    answer N ≤ (d : Cost) ↔ Recovers large d := by
  obtain ⟨_,_,_,_,chain,fit,_⟩ := plan_spec large
  exact (run_iff large fit.le chain (start_rep N) (fun _ => ⟨1,Or.inl rfl⟩) d).trans
    (compressed_price large d)

/-- The returned word is finite and is the exact least determining
    projection size, not merely within the odd-surcharge bounds. -/
theorem answer_exact (large : 16 ≤ depth N) :
    ∃ T : ℕ, answer N = (T : Cost) ∧ ∀ d, Recovers large d ↔ T ≤ d := by
  obtain ⟨T,h,_⟩ := exact_product large
  refine ⟨T,le_antisymm ((answer_iff large T).mpr ((h T).mpr le_rfl)) ?_,h⟩
  generalize e : answer N = a
  cases a using WithTop.recTopCoe with
  | top => exact le_top
  | coe n => exact WithTop.coe_le_coe.mpr ((h n).mp ((answer_iff large n).mp e.le))

end PartialComposition.Secret.Linear.ParityPrice.Tariff
