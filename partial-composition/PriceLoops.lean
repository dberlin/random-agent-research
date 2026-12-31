module

public import PricePatch

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
variable {m N : ℕ}

/-- Every candidate, including infinity, causes a visit. -/
def reduce (f : Bits m → Cost) : List (Bits m) → Cost × ℕ
  | [] => (⊤,0)
  | u::xs =>
    let z := reduce f xs
    (min (f u) z.1,z.2+1)

lemma reduce_spec (f : Bits m → Cost) (xs : List (Bits m)) :
    reduce f xs = (xs.foldr (fun a v => min (f a) v) ⊤,xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [reduce,ih]; rfl

/-- Each output visits one full XOR fiber and costs one more visit to
    store its minimum. No table of intermediate pair costs is needed. -/
def extend (C D : Vector Cost (2^m)) : (j : ℕ) → j ≤ 2^m → Vector Cost j × ℕ
  | 0,_ => (#v[],0)
  | j+1,h =>
    let a := extend C D j (Nat.le_of_succ_le h)
    let b := reduce (fun u => load C u + load D (shift (word m ⟨j,h⟩) u)) (scan m)
    (a.1.push b.1,a.2+b.2+1)

lemma extend_spec (C D : Vector Cost (2^m)) (j : ℕ) (h : j ≤ 2^m) :
    (∀ i (hi : i < j), (extend C D j h).1[i] =
      convolve (load C) (load D) (word m ⟨i,hi.trans_le h⟩)) ∧
    (extend C D j h).2 = j * (2^m+1) := by
  induction j with
  | zero => exact ⟨by intro i hi; omega,by rw [Nat.zero_mul]; rfl⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (Nat.le_of_succ_le h)
    rw [extend,reduce_spec,scan_length]
    constructor
    · intro i hi
      dsimp only
      by_cases lt : i < j
      · rw [Vector.getElem_push_lt lt]
        exact a i lt
      have e : i = j := by omega
      subst i
      rw [Vector.getElem_push_eq]
      rfl
    · dsimp only
      rw [b,Nat.succ_mul,Nat.add_assoc]

def update (C D : Vector Cost (2^m)) := extend C D (2^m) le_rfl

lemma update_spec (C D : Vector Cost (2^m)) :
    update C D = (store (convolve (load C) (load D)),2^m * (2^m+1)) := by
  obtain ⟨a,b⟩ := extend_spec C D (2^m) le_rfl
  refine Prod.ext ?_ b
  change (extend C D (2^m) le_rfl).1 = _
  ext i hi
  rw [a i hi,store,Vector.getElem_ofFn]

/-- Store one additional cell from every row. Induction over r, not
    enumeration of k-tuples. The zero-th row has S cells plus one copy. -/
def sweep (C : Vector Cost (2^m)) : (r : ℕ) →
    (Vector Cost (2^m) × Vector Cost (r+1)) × ℕ
  | 0 => ((store (origin m),#v[0]),2^m+1)
  | r+1 =>
    let a := sweep C r
    let b := update C a.1.1
    ((b.1,a.1.2.push (load b.1 (blank m))),a.2+b.2+1)

lemma sweep_spec (C : Vector Cost (2^m)) (r : ℕ) :
    sweep C r = (cache C r,2^m+1+r*(2^m*2^m+2^m+1)) := by
  induction r with
  | zero => simp [sweep,cache]
  | succ r ih =>
    rw [sweep,ih,update_spec,cache]
    apply Prod.ext
    · rfl
    · dsimp only; ring

end PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
