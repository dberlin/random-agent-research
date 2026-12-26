module

public import PrimeLookup

@[expose] public section

namespace PrimeLookup

open Finset

variable {p : ℕ} {α L : Type*} {ι : Type}

/-- A single unit-weight gate, with the same residue test at every level. -/
noncomputable def residueBit (q : ℕ) (S : Finset ι) (f : ι → (α → Bool) → Bool)
    (x : α → Bool) : Bool :=
  decide ((∑ i ∈ S, ((f i x).toNat : ZMod q)).val = q - 1)

private theorem residueBit_value (q : ℕ) (S : Finset ι) (f : ι → (α → Bool) → Bool)
    (x : α → Bool) :
    ((residueBit q S f x).toNat : ℤ) = lastResidue q (∑ i ∈ S, (f i x).toNat) := by
  unfold residueBit lastResidue
  rw [← Nat.cast_sum, ZMod.val_natCast]
  split <;> simp_all

/-- Unshared upper trees with unit edges, no skips and no offsets. The cost counts
all incoming edges of all gates; each of the `S.card` children has cost `c`. -/
inductive ResidueTree (p : ℕ) (α : Type*) : List ℕ+ → ((α → Bool) → Bool) → ℕ → Prop where
  | input (i : α) : ResidueTree p α [] (fun x => x i) 0
  | gate (a : ℕ+) {es : List ℕ+} {ι : Type} (S : Finset ι) (f : ι → (α → Bool) → Bool)
      (c : ℕ) (hf : ∀ i ∈ S, ResidueTree p α es (f i) c) :
      ResidueTree p α (a :: es) (residueBit (p ^ (a : ℕ)) S f) (S.card * (c + 1))

theorem ResidueTree.signal {es : List ℕ+} {f : (α → Bool) → Bool} {c : ℕ}
    (h : ResidueTree p α es f c) : UpperSignal p α es f := by
  induction h with
  | input i => exact .input i
  | gate a S f c _ ih =>
    unfold residueBit
    simpa only [Int.cast_zero, Int.cast_one, one_mul, zero_add] using
      UpperSignal.gate a (fun z => decide (z.val = p ^ (a : ℕ) - 1)) (fun _ => 1) S 0 f ih

private theorem lastResidue_and {q : ℕ} (hq : 0 < q) (x : Fin (q - 1) → Bool) :
    lastResidue q (∑ i, (x i).toNat) = ∏ i, ((x i).toNat : ℤ) := by
  by_cases h : ∀ i, x i = true
  · simp [lastResidue, h, Nat.mod_eq_of_lt (show q - 1 < q by omega)]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have ht : (∑ j, (x j).toNat) < ∑ _j : Fin (q - 1), (1 : ℕ) :=
    sum_lt_sum (fun j _ => (x j).toNat_le) ⟨i, mem_univ _, by simp [hi]⟩
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
  rw [prod_eq_zero (mem_univ i) (by simp [hi])]
  simp [lastResidue, Nat.mod_eq_of_lt (ht.trans (by omega : q - 1 < q)), ht.ne]

/-- Tree cost for one block of `upperT p es` formal inputs. -/
def groupWires (p : ℕ) : List ℕ+ → ℕ
  | [] => 0
  | a :: es => (p ^ (a : ℕ) - 1) * (groupWires p es + 1)

private theorem regroup_product [Fintype L] {m n : ℕ} (e : Fin m × Fin n ≃ L)
    (v : L → ℤ) : (∏ i, ∏ j, v (e (i, j))) = ∏ l, v l := by
  rw [← Fintype.prod_prod_type (fun ij => v (e ij)), e.prod_comp]

/-- Successive conjunctions of `q - 1` children. A block at depth zero
is one formal input. No injectivity of the labelling is needed. -/
theorem conjunctionTree (hp : p.Prime) (es : List ℕ+) (z : Fin (upperT p es) → α) :
    ∃ f, ResidueTree p α es f (groupWires p es) ∧
      ∀ x, ((f x).toNat : ℤ) = ∏ i, ((x (z i)).toNat : ℤ) := by
  induction es with
  | nil =>
    refine ⟨_, .input (z ⟨0, Nat.zero_lt_one⟩), ?_⟩
    intro x
    exact (Fin.prod_univ_one (fun i => ((x (z i)).toNat : ℤ))).symm
  | cons a es ih =>
    let e : Fin (p ^ (a : ℕ) - 1) × Fin (upperT p es) ≃ Fin (upperT p (a :: es)) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_prod, upperT, mul_comm])
    choose f hf hv using fun i => ih (fun j => z (e (i, j)))
    refine ⟨residueBit (p ^ (a : ℕ)) univ f, ?_, ?_⟩
    · simpa only [groupWires, card_univ, Fintype.card_fin] using
        ResidueTree.gate a univ f (groupWires p es) (fun i _ => hf i)
    intro x
    rw [residueBit_value, lastResidue_and (pow_pos hp.pos _) (fun i => f i x)]
    simp only [hv]
    exact regroup_product e (fun i => ((x (z i)).toNat : ℤ))

/-- Number of group products entering the penultimate layer. -/
def productGroups (p : ℕ) (a : ℕ+) (s : ℕ) :=
  p ^ (a : ℕ) - 1 + s * (p ^ (a : ℕ)).totient

abbrev ProductTerm (p : ℕ) (a : ℕ+) (s : ℕ) := Finset (Fin (productGroups p a s))

/-- Includes all copies of the group trees, edges entering subset gates, and
parallel output edges. Sharing the group trees is not needed for the bound. -/
def productWireCap (p : ℕ) (a : ℕ+) (es : List ℕ+) (s : ℕ) :=
  2 ^ productGroups p a s * (productGroups p a s * (groupWires p es + 1) + p ^ (s + 1) - 1)

theorem productWireBound {a : ℕ+} {s : ℕ} (es : List ℕ+) (w : ProductTerm p a s → ℤ)
    (hw : ∀ T, (w T).natAbs < p ^ (s + 1)) :
    (∑ T, (T.card * (groupWires p es + 1) + (w T).natAbs)) ≤ productWireCap p a es s := by
  let k := productGroups p a s * (groupWires p es + 1) + p ^ (s + 1) - 1
  calc
    _ ≤ ∑ _T : ProductTerm p a s, k := by
      apply sum_le_sum
      intro T _
      have ht : T.card ≤ productGroups p a s := by simpa using card_le_univ T
      have := Nat.mul_le_mul_right (groupWires p es + 1) ht
      have := hw T
      unfold k
      omega
    _ = _ := by simp [k, productWireCap, ProductTerm, Fintype.card_finset]

/-- For every labelling of `D + 1` pins, the same integer multiplicities
synthesize `p^s` times their product. The index and wire bound are independent
of the labelling and the input alphabet. -/
theorem upper_product_synthesis [Fintype L] (hp : p.Prime) (a : ℕ+) (es : List ℕ+) (s : ℕ)
    (hL : Fintype.card L = upperT p (a :: es) + s * upperL p (a :: es)) :
    ∃ (w : ProductTerm p a s → ℤ) (f : (L → α) → ProductTerm p a s → (α → Bool) → Bool),
      (∀ T, 0 ≤ w T ∧ (w T).natAbs < p ^ (s + 1)) ∧
      (∀ z T, UpperSignal p α (a :: es) (f z T)) ∧
      (∀ z T, ResidueTree p α (a :: es) (f z T) (T.card * (groupWires p es + 1))) ∧
      (∑ T, (T.card * (groupWires p es + 1) + (w T).natAbs)) ≤ productWireCap p a es s ∧
      ∀ z x, (∑ T, w T * (f z T x).toNat) ≡
        (p : ℤ) ^ s * ∏ l, ((x (z l)).toNat : ℤ) [ZMOD (p : ℤ) ^ (s + 1)] := by
  let n := productGroups p a s
  let e : Fin n × Fin (upperT p es) ≃ L := Fintype.equivOfCardEq (by
    rw [hL, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp only [n, productGroups, upperT, upperL]
    ring)
  choose g hg hv using fun (z : L → α) (i : Fin n) =>
    conjunctionTree hp es (fun j => z (e (i, j)))
  obtain ⟨m, hm, hsum⟩ := lastResidue_conjunction hp a.pos s (univ : Finset (Fin n))
    (by rw [card_univ, Fintype.card_fin]; rfl)
  let w := fun T => (m T : ℤ)
  let f := fun (z : L → α) (T : Finset (Fin n)) => residueBit (p ^ (a : ℕ)) T (g z)
  have hf (z T) : ResidueTree p α (a :: es) (f z T) (T.card * (groupWires p es + 1)) :=
    .gate a T (g z) (groupWires p es) (fun i _ => hg z i)
  have hw (T) : (w T).natAbs < p ^ (s + 1) := by simpa only [w, Int.natAbs_natCast] using hm T
  refine ⟨w, f, fun T => ⟨Int.natCast_nonneg _, hw T⟩, fun z T => (hf z T).signal, hf,
    productWireBound es w hw, ?_⟩
  intro z x
  have h := hsum (fun i => g z i x)
  rw [powerset_univ] at h
  simp only [hv] at h
  rw [regroup_product e (fun l => ((x (z l)).toNat : ℤ))] at h
  simpa only [f, w, residueBit_value] using h

/-- Modular form of the synthesized sum for use at the output gate. -/
theorem product_sum_zmod [Fintype ι] [Fintype L] {s : ℕ}
    (w : ι → ℤ) (b : ι → Bool) (v : L → Bool)
    (h : (∑ i, w i * (b i).toNat) ≡
      (p : ℤ) ^ s * ∏ l, ((v l).toNat : ℤ) [ZMOD (p : ℤ) ^ (s + 1)]) :
    (∑ i, (w i : ZMod (p ^ (s + 1))) * (b i).toNat) =
      (p : ZMod (p ^ (s + 1))) ^ s * ∏ l, ((v l).toNat : ZMod (p ^ (s + 1))) := by
  rw [← Nat.cast_pow p (s + 1), ← ZMod.intCast_eq_intCast_iff] at h
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_prod] using h

end PrimeLookup
