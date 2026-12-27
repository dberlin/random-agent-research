module

public import Mathlib

@[expose] public section

/-!
The hard families of the section "The family".

At scale `k` there are `n = 4^k` sites in `2^k` consecutive groups of `2^k` sites. Each site
has a value bit and a mask bit; a group outputs the OR of the ANDs of its pairs. Three lists
of `m` addresses of `k` bits select group outputs, giving words `X, Y, Z`. With `L` auxiliary
bits the function is `PAR(u) ⊕ 1[wt(X ⊕ Y ⊕ Z) ≤ m/16]`.

The first family has `m = 8h² = 32k²`, `L = h³ = 8k³` (`h = 2k`); the second has
`m = 8h³ = 64k³` and no auxiliary bits.
-/

namespace VectorScores

/-- A site: its group and its index in the group. -/
abbrev Site (k : ℕ) := Fin (2 ^ k) × Fin (2 ^ k)

/-- Input variables at one scale: values, masks, address bits (word, position, bit), auxiliaries. -/
abbrev Var (k m L : ℕ) := (Site k ⊕ Site k) ⊕ ((Fin 3 × Fin m × Fin k) ⊕ Fin L)

namespace Var

variable {k m L : ℕ}

abbrev val (s : Site k) : Var k m L := .inl (.inl s)
abbrev mask (s : Site k) : Var k m L := .inl (.inr s)
abbrev addr (w : Fin 3) (p : Fin m) (j : Fin k) : Var k m L := .inr (.inl (w, p, j))
abbrev aux (a : Fin L) : Var k m L := .inr (.inr a)

end Var

def varCount (k m L : ℕ) : ℕ := (2 ^ k * 2 ^ k + 2 ^ k * 2 ^ k) + (3 * (m * k) + L)

/-- The explicit input order: values, masks, addresses, auxiliaries. -/
def varEquiv (k m L : ℕ) : Var k m L ≃ Fin (varCount k m L) :=
  (Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
      (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

section Fam

variable {k m L : ℕ}

def groupOut (x : Var k m L → Bool) (g : Fin (2 ^ k)) : Bool :=
  decide (∃ j, x (.val (g, j)) = true ∧ x (.mask (g, j)) = true)

/-- The bit selected by address `p` of word `w`: the output of the group whose index has the
address bits as binary digits. -/
def selBit (x : Var k m L → Bool) (w : Fin 3) (p : Fin m) : Bool :=
  decide (∃ g : Fin (2 ^ k), (∀ j : Fin k, x (.addr w p j) = (g : ℕ).testBit j) ∧
    groupOut x g = true)

def xorBit (x : Var k m L → Bool) (p : Fin m) : Bool :=
  (selBit x 0 p ^^ selBit x 1 p) ^^ selBit x 2 p

def xorWeight (x : Var k m L → Bool) : ℕ := (Finset.univ.filter fun p => xorBit x p = true).card

def auxParity (x : Var k m L → Bool) : Bool :=
  decide ((Finset.univ.filter fun a => x (.aux a) = true).card % 2 = 1)

end Fam

/-- The function at scale `k` with `16 m'` positions per word, threshold `m'`, `L` auxiliaries. -/
def fam (k m' L : ℕ) (x : Var k (16 * m') L → Bool) : Bool :=
  auxParity x ^^ decide (xorWeight x ≤ m')

/-- Scale parameters of a family: a sixteenth of the word length, and the auxiliary count. -/
structure Spec where
  words : ℕ → ℕ
  aux : ℕ → ℕ

namespace Spec

variable (S : Spec)

def len (k : ℕ) : ℕ := varCount k (16 * S.words k) (S.aux k)

/-- The largest scale `k ≥ 4` whose length is at most `N` (zero if there is none). -/
def scale (N : ℕ) : ℕ := Nat.findGreatest (fun k => 4 ≤ k ∧ S.len k ≤ N) N

/-- The family on `N` inputs: use the first `len k` inputs at the scale `k` of `N`, ignore the
others; zero below the first scale. -/
def famN (N : ℕ) (x : Fin N → Bool) : Bool :=
  if h : 4 ≤ S.scale N ∧ S.len (S.scale N) ≤ N then
    fam (S.scale N) (S.words (S.scale N)) (S.aux (S.scale N))
      (fun v => x (Fin.castLE h.2 (varEquiv _ _ _ v)))
  else false

end Spec

/-- First family: `m = 32k² = 8h²`, `L = 8k³ = h³`. -/
def spec1 : Spec := ⟨fun k => 2 * k ^ 2, fun k => 8 * k ^ 3⟩

/-- Second family (Corollary 8): `m = 64k³ = 8h³`, no auxiliaries. -/
def spec2 : Spec := ⟨fun k => 4 * k ^ 3, fun _ => 0⟩

theorem spec1_len (k : ℕ) : spec1.len k = 2 * 4 ^ k + 104 * k ^ 3 := by
  simp only [Spec.len, varCount, spec1]
  have h : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h]; ring

theorem spec2_len (k : ℕ) : spec2.len k = 2 * 4 ^ k + 192 * k ^ 4 := by
  simp only [Spec.len, varCount, spec2]
  have h : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h]; ring

/-- Extend an assignment of embedded variables by zero. -/
noncomputable def ext {U V : Type} (ι : U → V) (y : U → Bool) : V → Bool := Function.extend ι y fun _ => false

theorem ext_apply {U V : Type} {ι : U → V} (hι : Function.Injective ι) (y : U → Bool) (u : U) :
    ext ι y (ι u) = y u := hι.extend_apply _ _ _

namespace Spec

variable (S : Spec)

theorem le_len (k : ℕ) : k ≤ S.len k := by
  have h : k < 2 ^ k := Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold len varCount
  nlinarith

theorem scale_eq (hmono : StrictMono S.len) {k N : ℕ} (hk : 4 ≤ k) (h1 : S.len k ≤ N)
    (h2 : N < S.len (k + 1)) : S.scale N = k := by
  unfold scale
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(S.le_len k).trans h1, fun _ => ⟨hk, h1⟩, ?_⟩
  intro j hj _ hc
  exact absurd (lt_of_lt_of_le h2 ((hmono.monotone (Nat.succ_le_of_lt hj)).trans hc.2))
    (lt_irrefl _)

/-- At scale `k` the length-`N` function restricts to the scale-`k` function on the first
`len k` inputs. -/
theorem famN_ext {k N : ℕ} (hk : 4 ≤ k) (hs : S.scale N = k) (h1 : S.len k ≤ N) :
    ∃ ι : Var k (16 * S.words k) (S.aux k) → Fin N, Function.Injective ι ∧
      ∀ y, S.famN N (ext ι y) = fam k (S.words k) (S.aux k) y := by
  subst hs
  let ι : Var (S.scale N) (16 * S.words (S.scale N)) (S.aux (S.scale N)) → Fin N :=
    fun v => Fin.castLE h1 (varEquiv _ _ _ v)
  have hι : Function.Injective ι := fun a b h =>
    (varEquiv _ _ _).injective (Fin.castLE_injective h1 h)
  refine ⟨ι, hι, fun y => ?_⟩
  unfold famN
  split
  · congr 1
    funext v
    exact ext_apply hι y v
  · exact absurd (And.intro hk h1) ‹_›

end Spec

theorem spec1_strictMono : StrictMono spec1.len := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [spec1_len, spec1_len]
  have h : (4 : ℕ) ^ k < 4 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
  have h3 : k ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ k) 3
  omega

theorem spec2_strictMono : StrictMono spec2.len := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [spec2_len, spec2_len]
  have h : (4 : ℕ) ^ k < 4 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
  have h3 : k ^ 4 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ k) 4
  omega

end VectorScores
