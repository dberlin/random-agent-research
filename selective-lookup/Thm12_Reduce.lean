module

public import Thm12_Quad
public import Thm6_Reduce

/-!
# Theorem 12: from affine pieces to paths

"All paths and the converse price", up to the affine pieces. For a typed
depth-five net, a probe of an address gate is one equation, a probe of a table
gate is constant on the address cube, and a probe of an AND is resolved by
revealing *both* its address factors (including on a zero branch). So every
path domain of at most `h` probes is a disjoint union of sets cut out of the
cube by at most `2h` equations "address gate = value" (`Net5.dom`), and a bias
bound on all such sets (`Net5.AffSep`) gives the separation property
(`Net5.separated_of_affSep`).

`CoreExistence` is the remaining statement about nets, and
`main_of_core : CoreExistence → Theorem12Main`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6 (Probe split_bound' ite_pos' ite_neg')

variable {b B : ℕ}

/-- The Hamming weight of a table. -/
def wtT (y : Word b → Bool) : ℕ := (univ.filter fun u => y u = true).card

theorem hd_eq_wtT (Y Y' : Word b → Bool) : hd Y Y' = wtT (addTable Y Y') := by
  unfold hd wtT addTable
  congr 1

theorem tableSign_xor (a c : Bool) : tableSign (xor a c) = tableSign a * tableSign c := by
  cases a <;> cases c <;> simp [tableSign]

namespace Net5

variable (N : Net5 b B)

/-- The set cut out of the free cube by the equations `es` "gate = value",
the gates evaluated at the zero table. -/
def dom (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (es : List Probe) :
    Finset (Fin B → Word b) :=
  (Thm6.cube free pin).filter fun x => ∀ e ∈ es, N.val (zeroTable, x) e.1 e.2.1 = e.2.2

/-- Equations on address gates of the two linear layers. -/
def AddrProbes (es : List Probe) : Prop :=
  ∀ e ∈ es, e.1 ≤ 2 ∧ e.2.1 < N.width e.1 ∧ N.AddrDep e.1 e.2.1

/-- On every set cut out of the free cube by at most `t` equations on address
gates of the linear layers, every table difference of weight at least `t₀` has
bias at most `τ`. -/
def AffSep (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (t t₀ : ℕ) (τ : ℝ) : Prop :=
  ∀ es : List Probe, N.AddrProbes es → es.length ≤ t → ∀ y : Word b → Bool, t₀ ≤ wtT y →
    |∑ x ∈ N.dom free pin es, tableSign (N.val (y, x) 4 0)| ≤ τ * ((N.dom free pin es).card : ℝ)

/-- A probe of a typed net is a disjoint union of conjunctions of at most two
equations on address gates. -/
theorem probe_split (hN : N.WF) (hT : N.Typed) (Y₀ : Word b → Bool)
    (p : Probe) (hp : p.1 < 4 ∧ p.2.1 < N.width p.1) :
    ∃ fam : List (List Probe), (∀ e ∈ fam, e.length ≤ 2 ∧ N.AddrProbes e) ∧
      ∀ x : Fin B → Word b, (if N.val (Y₀, x) p.1 p.2.1 = p.2.2 then (1 : ℝ) else 0) =
        (fam.map fun e =>
          if (∀ a ∈ e, N.val (zeroTable, x) a.1 a.2.1 = a.2.2) then (1 : ℝ) else 0).sum := by
  obtain ⟨l, i, ans⟩ := p
  obtain ⟨hl, hi⟩ := hp
  simp only at hl hi ⊢
  have hconst : ∀ Q : Prop, (∀ x : Fin B → Word b, N.val (Y₀, x) l i = ans ↔ Q) →
      ∃ fam : List (List Probe), (∀ e ∈ fam, e.length ≤ 2 ∧ N.AddrProbes e) ∧
      ∀ x : Fin B → Word b, (if N.val (Y₀, x) l i = ans then (1 : ℝ) else 0) =
        (fam.map fun e =>
          if (∀ a ∈ e, N.val (zeroTable, x) a.1 a.2.1 = a.2.2) then (1 : ℝ) else 0).sum := by
    intro Q hQ
    by_cases hq : Q
    · refine ⟨[[]], ?_, fun x => ?_⟩
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        exact ⟨Nat.zero_le _, fun a ha => absurd ha List.not_mem_nil⟩
      · rw [ite_pos' ((hQ x).mpr hq)]
        simp
    · refine ⟨[], fun e he => absurd he List.not_mem_nil, fun x => ?_⟩
      rw [ite_neg' fun h => hq ((hQ x).mp h)]
      simp
  by_cases h3 : l = 3
  · subst h3
    obtain ⟨s₀, s₁, s₂, hsrc, ht, ha₁, ha₂, hval⟩ := N.val_and_typed hT hi
    have hs : s₁ < N.width 2 ∧ s₂ < N.width 2 := by
      constructor
      · have := hN 3 (by norm_num) le_rfl i hi s₁ (by rw [hsrc]; simp)
        simpa using this
      · have := hN 3 (by norm_num) le_rfl i hi s₂ (by rw [hsrc]; simp)
        simpa using this
    cases hc : N.val (Y₀, fun _ _ => false) 2 s₀
    · refine hconst (false = ans) fun x => ?_
      rw [hval, ht Y₀ x (fun _ _ => false), hc]
      simp
    · have hv : ∀ x : Fin B → Word b,
          N.val (Y₀, x) 3 i =
            (N.val (zeroTable, x) 2 s₁ && N.val (zeroTable, x) 2 s₂) := by
        intro x
        rw [hval, ht Y₀ x (fun _ _ => false), hc]
        simp
      have hok₁ : ((2 : ℕ), s₁, true).1 ≤ 2 ∧ s₁ < N.width 2 ∧ N.AddrDep 2 s₁ :=
        ⟨le_rfl, hs.1, ha₁⟩
      have hok₂ : ((2 : ℕ), s₂, true).1 ≤ 2 ∧ s₂ < N.width 2 ∧ N.AddrDep 2 s₂ :=
        ⟨le_rfl, hs.2, ha₂⟩
      cases ans
      · -- the AND is zero: first factor zero, or first one and second zero
        refine ⟨[[(2, s₁, false)], [(2, s₁, true), (2, s₂, false)]], ?_, fun x => ?_⟩
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · refine ⟨by simp, fun a ha => ?_⟩
            rw [List.mem_singleton] at ha
            subst ha
            exact ⟨le_rfl, hs.1, ha₁⟩
          · refine ⟨by simp, fun a ha => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact ⟨le_rfl, hs.1, ha₁⟩
            · exact ⟨le_rfl, hs.2, ha₂⟩
        · rw [hv]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
          cases N.val (zeroTable, x) 2 s₁ <;> cases N.val (zeroTable, x) 2 s₂ <;> norm_num
      · refine ⟨[[(2, s₁, true), (2, s₂, true)]], ?_, fun x => ?_⟩
        · intro e he
          rw [List.mem_singleton] at he
          subst he
          refine ⟨by simp, fun a ha => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨le_rfl, hs.1, ha₁⟩
          · exact ⟨le_rfl, hs.2, ha₂⟩
        · rw [hv]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
          cases N.val (zeroTable, x) 2 s₁ <;> cases N.val (zeroTable, x) 2 s₂ <;> norm_num
  · have hl2 : l ≤ 2 := by omega
    rcases hT.low l hl2 i hi with had | htd
    · refine ⟨[[(l, i, ans)]], ?_, fun x => ?_⟩
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        refine ⟨by simp, fun a ha => ?_⟩
        rw [List.mem_singleton] at ha
        subst ha
        exact ⟨hl2, hi, had⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        rw [had Y₀ zeroTable x]
    · refine hconst (N.val (Y₀, fun _ _ => false) l i = ans) fun x => ?_
      rw [htd Y₀ x (fun _ _ => false)]

/-- **From affine pieces to paths.** -/
theorem separated_of_affSep (hN : N.WF) (hT : N.Typed)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h t₀ : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hA : N.AffSep free pin (2 * h) t₀ τ) : Separated N.circuit free pin h t₀ τ := by
  intro Y₀ ps hv hlen Y Y' hfar
  set y : Word b → Bool := addTable Y Y' with hy
  have hwt : t₀ ≤ wtT y := by rw [hy, ← hd_eq_wtT]; exact hfar
  have hsum : ∀ x, tableSign (N.circuit.eval (Y, x)) * tableSign (N.circuit.eval (Y', x)) =
      tableSign (N.val (y, x) 4 0) := by
    intro x
    rw [N.circuit_eval hN, N.circuit_eval hN, hy]
    rw [show (addTable Y Y' : Word b → Bool) = fun u => xor (Y u) (Y' u) from rfl]
    rw [N.out_add hT, tableSign_xor]
  have hdom : ∀ x, x ∈ pathDomain N.circuit free pin Y₀ ps ↔
      x ∈ Thm6.cube free pin ∧ ∀ p ∈ ps, N.val (Y₀, x) p.1 p.2.1 = p.2.2 := by
    intro x
    simp only [pathDomain, mem_filter]
    refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
    obtain ⟨h1, h2⟩ := hv p hp
    have h4 : p.1 ≠ 4 := by omega
    rw [N.circuit_vals hN (Y₀, x) p.1 (by omega) p.2.1 (by simpa [circuit, cwidth, h4] using h2)]
  have hbound := split_bound' (Thm6.cube free pin)
    (fun (e : Probe) (x : Fin B → Word b) => N.val (zeroTable, x) e.1 e.2.1 = e.2.2)
    (fun (p : Probe) (x : Fin B → Word b) => N.val (Y₀, x) p.1 p.2.1 = p.2.2)
    (fun e : Probe => e.1 ≤ 2 ∧ e.2.1 < N.width e.1 ∧ N.AddrDep e.1 e.2.1) 2 (2 * h)
    (fun x => tableSign (N.val (y, x) 4 0)) τ (N.dom free pin)
    (fun es x => by simp [dom])
    (fun es hg hl => hA es hg hl y hwt) ps
    (fun p hp => by
      obtain ⟨h1, h2⟩ := hv p hp
      have h4 : p.1 ≠ 4 := by omega
      obtain ⟨fam, hf1, hf2⟩ := N.probe_split hN hT Y₀ p
        ⟨h1, by simpa [circuit, cwidth, h4] using h2⟩
      exact ⟨fam, hf1, fun x _ => by convert hf2 x⟩)
    (Nat.mul_le_mul_left 2 hlen) (pathDomain N.circuit free pin Y₀ ps) hdom
  unfold pairBias
  rw [expect_eq_sum_div_card, sum_congr rfl fun x _ => hsum x]
  rcases (pathDomain N.circuit free pin Y₀ ps).eq_empty_or_nonempty with he | hne'
  · rw [he]
    simpa using hτ
  · have hpos : (0 : ℝ) < (pathDomain N.circuit free pin Y₀ ps).card := by
      exact_mod_cast hne'.card_pos
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hbound

end Net5

/-- **What remains of Theorem 12**: depth-five nets of size `O(M J)` all of
whose affine pieces separate distant table pairs. -/
def CoreExistence : Prop :=
  ∀ lam Δ P0 C₀ : ℝ, 0 < lam → 0 < Δ → lam / 2 < P0 → 0 < C₀ →
    ∃ c > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ A : ℝ, lam ≤ A →
      A ≤ b / (2 * Real.logb 2 b) → ∀ B : ℕ, (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∃ N : Net5 b B, N.WF ∧ N.Typed ∧
        (N.wireCount : ℝ) ≤ Cw * 2 ^ b * numScales lam A ∧
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ),
          (2 : ℝ) ^ b / (b : ℝ) ^ A ≤ free.card → ProbeOK lam Δ b free.card h →
          N.AffSep free pin (2 * h) (tZero P0 b)
            ((2 : ℝ) ^ (-(c * pStar lam b free.card h)))

/-- The reduction of `Theorem12Main` to `CoreExistence`. -/
theorem main_of_core (hcore : CoreExistence) : Theorem12Main := by
  intro lam Δ P0 C₀ hlam hΔ hP0 hC₀
  obtain ⟨c, hc, Cw, hCw, b₀, hb₀⟩ := hcore lam Δ P0 C₀ hlam hΔ hP0 hC₀
  refine ⟨c, hc, Cw, hCw, b₀, fun b hb A hA hA' B hB => ?_⟩
  obtain ⟨N, hN, hT, hW, hsep⟩ := hb₀ b hb A hA hA' B hB
  refine ⟨N.circuit, N.shape hN hT, by rw [N.totalWires_eq]; exact hW,
    N.linearInTable hN hT, N.quadraticInAddr hN hT, N.twoFunctions hN hT, ?_⟩
  intro free pin h h1 h2
  exact N.separated_of_affSep hN hT free pin h _ _ (Real.rpow_nonneg zero_le_two _)
    (hsep free pin h h1 h2)

end Thm12

end

end SelectiveLookup
