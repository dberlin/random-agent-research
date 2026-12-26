module
public import IndexedBitTime
public import LinearWiring
public import SweepColumns

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime

variable {N r i : ℕ}

/-- Convert the actual sweep's sign indices to binary columns once. -/
def machineColumns (N : ℕ) : Vector (Label N) (groups N) :=
  let h := (machine (labels N) (groups N) (groups N)).2.1
  Vector.ofFn fun j : Group N => (address 0 h[j.val]).1

theorem machineColumns_eq (N : ℕ) : machineColumns N = PrefixRank.columns N := by
  have hist := congrArg (fun p => p.2.1) (machine_spec (labels N) (le_refl (groups N)))
  dsimp only at hist
  rw [← Sweep.columns_eq]
  simp only [machineColumns, hist, address_spec, Sweep.columns]

/-- The numerical pattern index itself supplies the mask for the XOR fold. -/
def cachedReader (d : Vector (Label N) (groups N)) (x : Fin (2^groups N)) : Label N :=
  Fin.ofNat (2^labels N) (applyColumns (OrderedFiber.column (k:=labels N) (m:=groups N)
    (fun j : Group N => d[j.val])) (groups N) x.val)

theorem cachedReader_spec (N : ℕ) (x : Fin (2^groups N)) :
    cachedReader (N:=N) (machineColumns N) x = reader N (word (groups N) x) := by
  let f : ℕ → ℕ := fun y => (PrefixRank.sample N y).val
  have hz : f 0 = 0 := by simp [f, PrefixRank.sample_zero]
  have hc : ∀ j, j < groups N → OrderedFiber.column (k:=labels N) (m:=groups N)
      (fun a : Group N => (PrefixRank.columns N)[a.val]) j = f (2^j) := by
    intro j hj
    simp only [OrderedFiber.column, dite_eq_left hj]
    exact congrArg Fin.val (PrefixRank.column_eq (N:=N) ⟨j,hj⟩)
  rw [machineColumns_eq, cachedReader, applyColumns_congr (d:=fun j => f (2^j)) hc,
    expand_columns (m:=groups N) f hz (PrefixRank.sample_xor N) x.val x.isLt]
  simp only [f, PrefixRank.sample, Fin.ofNat_val_eq_self]

def cachedLast (d : Vector (Label N) (groups N)) (j : Fin i)
    (z : Fin (r * 2^groups N)) : Bool :=
  let p : Fin r × Fin (2^groups N) := finProdFinEquiv.symm z
  decide (cachedReader (N:=N) d p.2 = Fin.ofNat (2^labels N) j.val)

theorem cachedLast_spec (j : Fin i) (z : Fin (r * 2^groups N)) :
    cachedLast (N:=N) (r:=r) (machineColumns N) j z = Wiring.last j (Wiring.patterns N r z) := by
  let p : Fin r × Fin (2^groups N) := finProdFinEquiv.symm z
  change decide (cachedReader (N:=N) (machineColumns N) p.2 = Fin.ofNat (2^labels N) j.val) =
    decide (reader N (word (groups N) p.2) = Fin.ofNat (2^labels N) j.val)
  rw [cachedReader_spec]

/-- Emit all three matrices at each stage using the same column bank. -/
def cachedBuild (N : ℕ) (d : Vector (Label N) (groups N)) :
    (l : List ℕ) → Dense (inputs N l)
  | [] => .ports (0 : Fin 2) (1 : Fin 2)
  | t :: l =>
    let r := weight (bits N) l
    .layer false (Vector.ofFn fun j => Vector.ofFn (Wiring.first N t r (Wiring.rows N r j)))
      (.layer true (Vector.ofFn fun j => Vector.ofFn fun z =>
        Wiring.middle (Wiring.patterns N r j) (Wiring.rows N r z))
        (.layer false (Vector.ofFn fun j => Vector.ofFn (cachedLast (N:=N) (r:=r) d j))
          (cachedBuild N d l)))

theorem cachedBuild_eq (N : ℕ) (l : List ℕ) :
    cachedBuild N (machineColumns N) l = (Wiring.build N l).emit (Equiv.refl _) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [cachedBuild, ih, Wiring.build, Wiring.stage, Net.emit, Equiv.refl_apply,
      show ∀ (r i : ℕ) (j : Fin i), cachedLast (N:=N) (r:=r) (machineColumns N) j =
        fun z => Wiring.last j (Wiring.patterns N r z) from
          fun _ _ j => funext (cachedLast_spec j)]

def cachedCircuit (N : ℕ) : Dense N :=
  let d := machineColumns N
  .layer false (Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val = j.val))
    (cachedBuild N d (plan N))

theorem cachedCircuit_eq (N : ℕ) : cachedCircuit N = numericalCircuit N := by
  rw [cachedCircuit, cachedBuild_eq]
  rfl

#check machineColumns_eq
#print axioms machineColumns_eq
#check cachedReader_spec
#print axioms cachedReader_spec
#check cachedLast_spec
#print axioms cachedLast_spec
#check cachedBuild_eq
#print axioms cachedBuild_eq
#check cachedCircuit_eq
#print axioms cachedCircuit_eq
end PartialComposition.Secret.Linear.Sweep.BitTime
