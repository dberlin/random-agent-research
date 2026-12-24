module

public import PhaseBound
public import Synthesis
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section
namespace SymmetricPeriods

variable {p q b k d : ℕ}

/-- A single exponent and threshold for the whole nonuniform family.
    Count the inputs as well as the largest upper fan-in before repetition. -/
def PolynomialSize (p q b k d : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ e N : ℕ, ∀ n ≥ N, ∃ S, n+S+2 ≤ n^e ∧
    Network (Fin n) p q b k S d (fun B => F n B.card)

def FixedPeriod (p q : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ j N : ℕ, ∀ n ≥ N, Period (F n) n (q*p^j)

variable [Fact p.Prime] {K : Type} [Field K] [CharP K p] {ζ : K}

private theorem necessary (root : IsPrimitiveRoot ζ q) (hq : 1 < q) {F : ℕ → ℕ → Bool}
    (h : PolynomialSize p q b k d F) : FixedPeriod p q F := by
  classical
  obtain ⟨e, N, nets⟩ := h
  let j := e * exponent p q b k d
  let r := p^j
  let C := (2*q*r)^r
  refine ⟨j, max N (C+1), ?_⟩
  intro n hn i hi
  have big : C < n := (le_max_right _ _).trans hn
  have pos : 0 < n := Nat.zero_lt_of_lt big
  obtain ⟨S, size, net⟩ := nets n ((le_max_left ..).trans hn)
  have cost := net.cost root hq
  rw [Fintype.card_fin] at cost
  obtain ⟨J, inst, c, w, count, roots, eq⟩ := cost
  let f (z : ℕ) : K := (F n z).toNat
  have rep : Expansion f c w := eq
  have small : Fintype.card J ≤ n^j := by
    unfold j
    rw [pow_mul]
    exact count.trans (Nat.pow_le_pow_left size _)
  by_contra bad
  have ne : f (i+q*p^j) ≠ f i := by
    unfold f
    revert bad
    cases F n (i+q*p^j) <;> cases F n i <;> simp
  have test := (detects_power f (Fintype.card (Fin n)) q p j).mpr
    ⟨i, by simpa using hi, ne⟩
  have bound := phase_power root (by omega) (pow_pos (Fact.out : p.Prime).pos j)
    (by rw [Fintype.card_fin]; omega) rep roots test
  rw [Fintype.card_fin] at bound
  have gap : j+1 ≤ r := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have contradiction : n^r < n^r := calc
    _ ≤ C * Fintype.card J := bound
    _ ≤ C * n^j := Nat.mul_le_mul_left _ small
    _ < n * n^j := Nat.mul_lt_mul_of_pos_right big (pow_pos pos _)
    _ = n^(j+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right pos gap
  exact (Nat.lt_irrefl _) contradiction

omit [Fact p.Prime] in
private theorem pad {I : Type} [DecidableEq I] [Fintype I] {S : ℕ} {out : Signal I}
    (net : Network I p q b k S 1 out) (hd : 0 < d) : Network I p q b k S d out := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact net
    | succ d => exact Network.keep (ih (by omega))

private theorem sufficient [Algebra (ZMod p) K] (root : IsPrimitiveRoot ζ q) (hq : 1 < q)
    (hk : 0 < k) (hd : 0 < d) {F : ℕ → ℕ → Bool} (h : FixedPeriod p q F) :
    PolynomialSize p q b k d F := by
  obtain ⟨j, N, per⟩ := h
  let u := q*p^j
  have hu : 0 < u := Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _)
  refine ⟨2*u+1, max N (q+1), ?_⟩
  intro n hn
  have qn : q+1 ≤ n := (le_max_right ..).trans hn
  have hn3 : 3 ≤ n := by omega
  let M := 1+n*2
  refine ⟨M^u*q, ?_, ?_⟩
  · have sq : M ≤ n^2 := by
      have := Nat.mul_le_mul_left n hn3
      rw [pow_two]; unfold M; omega
    have le : n+2 ≤ M^u := (show n+2 ≤ M by unfold M; omega).trans
      (Nat.le_self_pow hu.ne' _)
    calc
      _ ≤ M^u * (q+1) := by rw [Nat.mul_succ]; omega
      _ ≤ (n^2)^u * n := Nat.mul_le_mul (Nat.pow_le_pow_left sq _) (by omega)
      _ = _ := by rw [pow_succ n (2*u), pow_mul n 2 u]
  · apply pad _ hd
    have hp : Period (F n) (Fintype.card (Fin n)) (q*p^j) := by
      rw [Fintype.card_fin]; exact per n ((le_max_left ..).trans hn)
    simpa only [Fintype.card_fin] using period_network root hq hk b hp

/-- Symmetry is required only of the output. No field, expansion or
    sufficiently-large-period witness is assumed on the circuit side. -/
theorem criterion (hpq : Nat.Coprime p q) (hq : 1 < q) (b : ℕ) (hk : 0 < k)
    (hd : 0 < d) (F : ℕ → ℕ → Bool) :
    PolynomialSize p q b k d F ↔ FixedPeriod p q F := by
  have : NeZero (q : ZMod p) := ⟨fun h => (Fact.out : p.Prime).coprime_iff_not_dvd.mp hpq
    ((ZMod.natCast_eq_zero_iff ..).mp h)⟩
  obtain ⟨ζ, root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) q
  exact ⟨necessary root hq, sufficient root hq hk hd⟩

end SymmetricPeriods
