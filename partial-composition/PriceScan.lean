module

public import BasisScan
public import TariffControl

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote
open LocalRead RecoveryBound Signal RowBasis RowBasis.Build
variable {N : ℕ}

/-- The greedy directory stays unchanged. Only the minimum weight is
    read from the scanned row; the row is never installed in the decoder. -/
def localPrice (N : ℕ) (W : Vector ℕ (2^labels N)) (l : List ℕ) : ℕ :=
  if h : target l < labels N then load W (selectRow N W ⟨target l,h⟩) else 0

lemma local_eq (v : Valid N) (l : List ℕ) (room : inputs N l < 2^labels N) :
    localPrice N (store (bank N)) l = price v l := by
  rw [localPrice,dite_eq_left (index_lt room),load_store,bank_eq]
  have h := Build.minimum v l room
  unfold generate at h
  rw [Vector.getElem_ofFn] at h
  exact h

structure Report where
  prices : List ℕ
  lower : ℕ
  upper : ℕ

/-- Stack order is the same as on the parsed schedule. Starting with one
    at the root we append a factor per step, recording repeated levels. -/
def quotePlan (N : ℕ) (W : Vector ℕ (2^labels N)) : List ℕ → Report
  | [] => ⟨[],1,1⟩
  | _::l =>
    let z := quotePlan N W l
    let a := localPrice N W l
    ⟨a::z.prices,z.lower*a,z.upper*(a+4)⟩

def listPrice (v : Valid N) : List ℕ → List ℕ
  | [] => []
  | _::l => price v l :: listPrice v l

theorem quote_eq (large : 16 ≤ depth N) {l : List ℕ} (fit : Fits N l)
    (chain : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) :
    let v := valid large
    quotePlan N (store (bank N)) l = ⟨listPrice v l,cost v 0 l,cost v 4 l⟩ := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [quotePlan,ih fit.tail.1 chain.tail,local_eq (valid large) l (label_room large fit.tail.1 chain.tail),
      listPrice,cost,Nat.add_zero]

/-- The low-signal and padded products through every intermediate layer,
    including all their factors, fit ordinary k-bit payloads. -/
def FitsWords (N : ℕ) (W : Vector ℕ (2^labels N)) : List ℕ → Prop
  | [] => 1 < 2^groups N
  | _::l => FitsWords N W l ∧ target l < labels N ∧
    localPrice N W l + 4 < 2^groups N ∧
    (quotePlan N W l).lower * localPrice N W l < 2^groups N ∧
    (quotePlan N W l).upper * (localPrice N W l + 4) < 2^groups N

end PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote
