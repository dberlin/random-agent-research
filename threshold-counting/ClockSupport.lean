module

public import ClockCompress

@[expose] public section

/-! Instrumented support repair: the twin of `ProductPanel.supported`. -/
namespace ThresholdCounting
open Counted Finset

lemma List.sum_map_le_mul {P : Type} (l : List P) (f : P → ℕ) {c : ℕ} (h : ∀ p ∈ l, f p ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    have h1 := h q (by simp)
    have h2 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

namespace ProductPanel
variable {I : Type} {A : I → Type}

/-- Repair of one coordinate: a table lookup, one comparison and, for a zero-mass letter, the
first maximizer of the mass over the letter roster. -/
def crepairAt (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (x : Word A) (i : I) :
    Counted (A i) := do
  tick (letters i).items.length
  let t ← clt 0 (w i (x i))
  if t then pure (x i)
  else cfirstMinimum (fun a => cneg (w i a)) (letters i).head (letters i).tail

lemma crepairAt_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (x : Word A) (i : I) :
    (crepairAt w letters x i).val = repair w letters x i := by
  by_cases h : 0 < w i (x i) <;> simp [crepairAt, repair, h, cfirstMinimum_val]

abbrev repB (alpha W : ℕ) : ℕ := alpha + (4 * W + 5)^2 + alpha * (2 * (4 * W + 5)^2 + (4 * W + 5)^2)

lemma crepairAt_cost {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {alpha W : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W) (x : Word A)
    (i : I) : (crepairAt w letters x i).cost ≤ repB alpha W := by
  have h1 := ha i
  have h2 := opCost_le' (Fits.zero (n := W)) (hW i (x i)) le_rfl le_rfl
  have h3 := cfirstMinimum_cost (fun a => cneg (w i a)) (letters i).head (letters i).tail
    (c := (4 * W + 5)^2) (s := W)
    (fun a => by simpa using opCost_le' (hW i a) (Fits.zero (n := W)) le_rfl le_rfl)
    (fun a => by simpa using (hW i a).neg)
  have h4 : (letters i).tail.length * (2 * (4 * W + 5)^2 + (4 * W + 5)^2) ≤
      alpha * (2 * (4 * W + 5)^2 + (4 * W + 5)^2) :=
    Nat.mul_le_mul_right _ ((letters i).tail_length_le.trans h1)
  by_cases h : 0 < w i (x i) <;>
    simp only [crepairAt, bind_cost, tick_cost, clt_cost, clt_val, h, decide_true, decide_false,
      ite_true, pure_cost, repB, Bool.false_eq_true, ite_false] <;> omega

/-- Repair of a whole word, charged coordinate by coordinate along the given order. -/
def crepairWord (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (x : Word A) : Counted (Word A) :=
  ⟨fun i => (crepairAt w letters x i).val,
    (order.items.map fun i => (crepairAt w letters x i).cost).sum⟩

lemma crepairWord_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (x : Word A) : (crepairWord w letters order x).val = repair w letters x :=
  funext (crepairAt_val w letters x)

lemma crepairWord_cost {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {alpha W : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W) (order : Order I)
    (x : Word A) : (crepairWord w letters order x).cost ≤ order.items.length * repB alpha W :=
  List.sum_map_le_mul _ _ fun i _ => crepairAt_cost ha hW x i

/-- Instrumented `prepared`: every evaluation first repairs its argument. -/
def cprepared (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (l : CTest A) : CTest A :=
  l.map fun t => ⟨t.scope, fun x => do
    let r ← crepairWord w letters order x
    t.eval r⟩

lemma cprepared_erase (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (l : CTest A) : erase (cprepared w letters order l) = prepared w letters (erase l) := by
  simp only [erase, cprepared, prepared, List.map_map, Function.comp_def,
    CFactor.erase, bind_val, crepairWord_val]

lemma cprepared_bdd {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {alpha W : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W) (order : Order I)
    {l : CTest A} {len e R : ℕ} (h : Bdd l len e R) :
    Bdd (cprepared w letters order l) len (e + order.items.length * repB alpha W) R := by
  refine ⟨by simpa [cprepared] using h.length, fun s hs x => ?_, fun s hs x => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have h1 := crepairWord_cost ha hW order x
    have h2 := h.cost t ht (crepairWord w letters order x).val
    simp only [bind_cost]; omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact h.bits t ht _

variable [Fintype I] [DecidableEq I] [∀ i, DecidableEq (A i)]

/-- Instrumented `supported`. -/
def csupported (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) {U : Type} (us : Roster U) (tests : U → CTest A) :
    Counted (Fin (count order.items.length us.items.length ρ) → Word A) := do
  let D ← ccompress w letters order d ρ hp us (fun u => cprepared w letters order (tests u))
  let out := fun j => crepairWord w letters order (D j)
  tick ((List.finRange (count order.items.length us.items.length ρ)).map fun j =>
    (out j).cost + 1).sum
  pure (fun j => (out j).val)

theorem csupported_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) {U : Type} (us : Roster U) (tests : U → CTest A) :
    (csupported w letters order d ρ hp us tests).val =
      (supported w letters order d ρ hp us (fun u => erase (tests u))).1 := by
  simp only [csupported, bind_val, pure_val, supported, ccompress_val, cprepared_erase, crepairWord_val]

lemma count_le_T {n n' h T : ℕ} {ρ : ℚ} (hp : 0 < ρ) (hn : n' ≤ n)
    (hT : 32 * (n + 1)^2 * (h + 1) * ⌈1/ρ⌉₊ ≤ T) : count n' h ρ ≤ T^2 := by
  have a4 : 2 * (n + 1) * (h+1) * ⌈1/ρ⌉₊ ≤ 32 * (n + 1)^2 * (h+1) * ⌈1/ρ⌉₊ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
  exact (count_le hp hn).trans (Nat.pow_le_pow_left (a4.trans hT) 2)

theorem csupported_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    {W alpha R : ℕ} (hW : ∀ i a, Fits (w i a) W) (ha : ∀ i, (letters i).items.length ≤ alpha)
    (d : ℕ) (T : ℕ) (ρ : ℚ) (hp : 0 < ρ) {U : Type} (us : Roster U) (tests : U → CTest A)
    (len e rb : ℕ) (ht : ∀ u, Bdd (tests u) len e R) (hρ : Fits ρ rb)
    (hT : 32 * (Fintype.card I + 1)^2 * (us.items.length + 1) * ⌈1/ρ⌉₊ ≤ T)
    (ha' : alpha ≤ T) (hl : len ≤ T) (he : e + Fintype.card I * repB alpha W ≤ T) (hR : R ≤ T)
    (hW' : W ≤ T) (hrb : rb ≤ T) (hpin : pinB (Fintype.card I) + (R+3)^2 ≤ T) :
    (csupported w letters order d ρ hp us tests).cost ≤
      T ^ (KK * (2^(d+1) - 1)) + T^2 * (T + 1) := by
  have hn : order.items.length = Fintype.card I := order.length
  have c1 := ccompress_cost_aux w letters order hW ha d T ρ hp us
    (fun u => cprepared w letters order (tests u)) len (e + Fintype.card I * repB alpha W) rb
    (fun u => by simpa [hn] using cprepared_bdd ha hW order (ht u)) hρ hT ha' hl he hR hW' hrb hpin
  have c2 : ((List.finRange (count order.items.length us.items.length ρ)).map fun j =>
      (crepairWord w letters order ((ccompress w letters order d ρ hp us
        (fun u => cprepared w letters order (tests u))).val j)).cost + 1).sum ≤
      count order.items.length us.items.length ρ * (T + 1) := by
    refine (List.sum_map_le_mul _ _ (c := T + 1) fun j _ => ?_).trans_eq (by simp)
    have := crepairWord_cost ha hW order ((ccompress w letters order d ρ hp us
        (fun u => cprepared w letters order (tests u))).val j)
    have e2 : order.items.length * repB alpha W = Fintype.card I * repB alpha W := by rw [hn]
    omega
  have c3 := count_le_T hp hn.le hT
  simp only [csupported, bind_cost, tick_cost, pure_cost]
  have : count order.items.length us.items.length ρ * (T + 1) ≤ T^2 * (T + 1) :=
    Nat.mul_le_mul_right _ c3
  omega

end ProductPanel
end ThresholdCounting
