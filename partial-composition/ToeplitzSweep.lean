module

public import ToeplitzTint
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
variable {m M : ℕ}

/-- The four counters enumerate respectively a scale, a diagonal, an
    offset and a color mask. No Fintype enumeration in the printer. -/
abbrev Registers (m : ℕ) := Fin m × (Fin (2^(2*m)) × Fin (2^m)) × Fin (2^m)

def unpack (m : ℕ) : Registers m ≃ Input m :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
    (Equiv.prodCongr (order _).symm (order _).symm) ((order m).symm.trans (digits m)))

def loops (m : ℕ) : List (Input m) :=
  let D := List.finRange (2^m)
  ((List.finRange m).product (((List.finRange (2^(2*m))).product D).product D)).map (unpack m)

def sweep (m M : ℕ) : List (Input m × Fin M) := (loops m).product (List.finRange M)

lemma once (m M : ℕ) : (sweep m M).Nodup := by
  apply List.Nodup.product _ (List.nodup_finRange _)
  exact (((List.nodup_finRange _).product (((List.nodup_finRange _).product
    (List.nodup_finRange _)).product (List.nodup_finRange _))).map (unpack m).injective)

lemma complete (s : Input m) (i : Fin M) : (s,i) ∈ sweep m M := by
  obtain ⟨⟨j,⟨u,v⟩,b⟩,rfl⟩ := (unpack m).surjective s
  exact List.mem_product.mpr ⟨List.mem_map.mpr ⟨(j,(u,v),b),by simp,rfl⟩,by simp⟩

lemma length (m M : ℕ) : (sweep m M).length = m*(2^m)^4*M := by
  classical
  have all : (sweep m M).toFinset = Finset.univ := by
    ext ⟨s,i⟩
    exact iff_of_true (List.mem_toFinset.mpr (complete s i)) (Finset.mem_univ _)
  rw [← List.toFinset_card_of_nodup (once m M),all,Finset.card_univ,Fintype.card_prod,
    ← Fintype.card_congr (unpack m)]
  simp only [Registers,Fintype.card_prod,Fintype.card_fin]
  rw [mul_comm 2 m,pow_mul]
  ring

/-- An exponent length is obtained by starting with one and doubling
    until the number of available names is at least twice the list size. -/
def advance (goal : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,d,_ => d
  | t+1,d,q => if goal ≤ q then d else advance goal t (d+1) (2*q)

private lemma advance_eq (g t d : ℕ) (low : d ≤ Nat.clog 2 g) (high : Nat.clog 2 g ≤ d+t) :
    advance g t d (2^d) = Nat.clog 2 g := by
  induction t generalizing d with
  | zero => rw [advance]; omega
  | succ t ih =>
    rw [advance]
    split
    · rename_i h
      exact Nat.le_antisymm low ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h)
    · rename_i h
      have lt : d < Nat.clog 2 g :=
        lt_of_not_ge (mt (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h)
      rw [← pow_succ']
      exact ih _ lt (by omega)

def bits (M : ℕ) := advance (2*M) (2*M) 0 1

lemma bits_eq (M : ℕ) : bits M = levels M :=
  advance_eq _ _ _ (Nat.zero_le _) (by rw [zero_add]; exact
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self : 2*M < 2^(2*M)).le)

end PartialComposition.Isolation.Toeplitz
