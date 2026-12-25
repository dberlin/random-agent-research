module
public import SweepColumns
public import BitExpansion

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank
open OrderedFiber LocalRead
variable {N : ℕ}

/-- Generate the two banks of columns, sharing the same cache. The `ofNat`
    casts just keep the indicated bit widths, including when a bank is empty. -/
def build (N : ℕ) : Table N :=
  let d := Sweep.columns N
  let v := rows 0 (next d) (groups N)
  let a := Vector.ofFn fun i : Fin (labels N) =>
    Fin.ofNat (2^groups N) (unrank d v (Fin.ofNat _ (2^i.val)) 0)
  let b := Vector.ofFn fun i : Fin (groups N-labels N) =>
    Fin.ofNat (2^groups N) (unrank d v 0 (2^i.val))
  ⟨fun i => a[i.val], fun i => b[i.val]⟩

theorem build_eq (v : Valid N) : build N = table v := by
  dsimp only [build, table]
  rw [Sweep.columns_eq]
  congr 1
  · funext i
    apply Fin.ext
    have lt : 2^i.val < 2^labels N := Nat.pow_lt_pow_right (by decide) i.isLt
    simp only [Vector.getElem_ofFn, unrank_eq v _ 0 (by positivity), Fin.val_ofNat,
      Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (bucket_lt v _ _)]
  · funext i
    apply Fin.ext
    have lt : 2^i.val < 2^(groups N-labels N) := Nat.pow_lt_pow_right (by decide) i.isLt
    simp only [Vector.getElem_ofFn, unrank_eq v _ _ lt, Fin.val_zero, Fin.val_ofNat,
      Nat.mod_eq_of_lt (bucket_lt v _ _)]

/-- No directory, printed list, or auxiliary witness is an input. -/
def generate (N : ℕ) (b : Fin (indexBits N (plan N)) → Bool) :=
  expandBits (build N) (plan N) (extend b)

theorem generate_spec (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    let out := generate N b
    let term := emitTerm N large (bitIndex N (plan N) b)
    out.1 = term.1 ∧ out.2.1 = term.2.1 ∧ out.2.2 = term.2.2 * groups N ∧
    out.2.2 ≤ 2 * groups N ^ (plan N).length * groups N := by
  rw [generate, build_eq (valid large)]
  exact shared_expansion large b

#check build_eq
#print axioms build_eq
#check generate_spec
#print axioms generate_spec
end PartialComposition.Secret.Linear.PrefixRank
