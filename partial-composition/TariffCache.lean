module

public import TariffLimits

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
variable {m N : ℕ}

/-- Random-access bank, written in numerical order from a register circuit
    with its input wires set to the current counter. -/
def store {α : Type} (f : Bits m → α) : Vector α (2^m) := Vector.ofFn fun i => f (word m i)

def load {α : Type} (A : Vector α (2^m)) (u : Bits m) : α := A[((word m).symm u).val]

lemma load_store {α : Type} (f : Bits m → α) : load (store f) = f := by
  funext u
  simp only [load,store,Vector.getElem_ofFn]
  exact congrArg f ((word m).apply_symm_apply u)

/-- Keep the latest full row plus the accumulated zero-column entries.
    The previous full row can be released after the next one is written. -/
def cache (C : Vector Cost (2^m)) : (n : ℕ) → Vector Cost (2^m) × Vector Cost (n+1)
  | 0 => (store (origin m),#v[0])
  | n+1 =>
    let prev := cache C n
    let D := store (convolve (load C) (load prev.1))
    (D,prev.2.push (load D (blank m)))

lemma cache_spec (C : Bits m → Cost) (n : ℕ) :
    load (cache (store C) n).1 = row C n ∧
    ∀ j (h : j ≤ n), (cache (store C) n).2[j] = row C j (blank m) := by
  induction n with
  | zero =>
    constructor
    · rw [cache,row]; exact load_store _
    intro j hj
    have : j = 0 := by omega
    subst j
    simp [cache,row,origin]
  | succ n ih =>
    have e : load (store (convolve (load (store C)) (load (cache (store C) n).1))) = row C (n+1) := by
      rw [load_store,load_store,ih.1,row]
    constructor
    · exact e
    intro j hj
    rw [cache]
    dsimp only
    by_cases h : j < n+1
    · rw [Vector.getElem_push_lt h]
      exact ih.2 j (by omega)
    have eq : j = n+1 := by omega
    subst j
    rw [Vector.getElem_push_eq,e]

/-- The bank may be read at a masked address only after the actual
    column weights have been generated and bounded. -/
def layer (N t : ℕ) (l : List ℕ) (W : Vector ℕ (2^labels N)) (P : Vector Cost (2^labels N)) :=
  let C := store (scatter N t l (load P))
  let Z := (cache C (groups N)).2
  store (m:=labels N) fun u => Z[(Fin.ofNat (groups N + 1) (load W u)).val]

lemma layer_spec (N t : ℕ) (l : List ℕ) (p : Table N) :
    layer N t l (store (bank N)) (store p) = store (advance N (bank N) t l p) := by
  unfold layer advance
  simp only [load_store]
  apply congrArg store
  funext u
  have e := (cache_spec (scatter N t l p) (groups N)).2 (bank N u) (bank_fit u)
  simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bank_fit u))] using e

end PartialComposition.Secret.Linear.ParityPrice.Tariff
