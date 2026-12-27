import Mathlib
import Uniform
import Switching.Defs
import Switching.Encode
import Switching.Count
import Switching.Trees
import Switching.Rounds
import Switching.WireTools

/-!
# Section 5: constant-depth preprocessing below the modular layers

* `DepthThree.Switching.switching_lemma` / `switching_lemma'` (in `Switching/Count.lean`):
  Lemma 11, switching whole letters, as a counting statement.
* `DepthThree.Switching.theorem12`: Theorem 12.  An AND/OR circuit `C : AOCircuit n A₅` with
  `S` gates and levels below `D` is put below a depth-three modular circuit
  `Γ : GCircuit m (Fin n → A₅)` each of whose input wires reads one source (a letter or a gate of
  `C`) and carries an arbitrary function of it; only the wires of `Γ` are counted.

The proof of Theorem 12 uses Lemma 11 (through `rounds`) and Theorem 2
(`headline_local_uniform`) as proved theorems.
-/

namespace DepthThree
namespace Switching

open Classical

/-- Every input wire of the modular circuit `Γ` reads one source, a letter of the word or a gate
of the AND/OR circuit `C`, and carries an arbitrary function of it into `ZMod m`. -/
def ReadsSources {m n : ℕ} {α : Type} (Γ : GCircuit m (Fin n → α)) (C : AOCircuit n α) : Prop :=
  ∀ e : Fin Γ.nIW,
    (∃ (p : Fin n) (φ : α → ZMod m), ∀ w, Γ.iwFn e w = φ (w p)) ∨
    (∃ (g : Fin C.S) (ψ : Bool → ZMod m), ∀ w, Γ.iwFn e w = ψ (C.val w g))

/-- The combinatorial core of Theorem 12: after the restriction and the re-centering, the
circuit becomes a depth-three circuit with `t`-local input wires on `n'` letters and at most
`(60 ^ t + 1)` times as many wires. -/
theorem exists_local_circuit {m n : ℕ} (C : AOCircuit n (alternatingGroup (Fin 5)))
    (D t A n' : ℕ) (hD : 1 ≤ D) (hS : 1 ≤ C.S) (ht : 1 ≤ t) (hA : 2 ≤ A)
    (hAt : 2 * C.S ≤ A ^ t) (hlev : ∀ g, C.level g < D)
    (hn' : n' = n / ((16 * 60 ^ 2 * Nat.clog 2 (4 * C.S)) ^ (D - 1) *
      (8 * 60 ^ 2 * Nat.clog 2 (4 * C.S) * A)))
    (f : alternatingGroup (Fin 5) → Bool)
    (Γ : GCircuit m (Fin n → alternatingGroup (Fin 5))) (hread : ReadsSources Γ C)
    (hout : ∀ w, Γ.out w = f (List.ofFn w).prod) :
    ∃ (b : alternatingGroup (Fin 5)) (Γ' : GCircuit m (Fin n' → alternatingGroup (Fin 5))),
      Γ'.Local t ∧ (∀ z, Γ'.out z = f ((List.ofFn z).prod * b)) ∧
      Γ'.wires ≤ (60 ^ t + 1) * Γ.wires := by
  have key : ∀ L, L = n / ((16 * Fintype.card (alternatingGroup (Fin 5)) ^ 2 *
      Nat.clog 2 (4 * C.S)) ^ (D - 1) * (8 * Fintype.card (alternatingGroup (Fin 5)) ^ 2 *
      Nat.clog 2 (4 * C.S) * A)) →
      ∃ σ : Fin n → alternatingGroup (Fin 5) ⊕ Fin L, IsSub σ ∧
        ∀ g, ∃ T : LTree (Fin L) (alternatingGroup (Fin 5)), T.depth < t ∧
          ∀ w, T.eval w = C.val (subst σ w) g := by
    rintro L rfl
    exact rounds C D t A hD hS ht hA hAt hlev
  obtain ⟨σ, ⟨pos, hmono, hpos⟩, htree⟩ := key n' (by rw [hn', card_A5])
  choose T hTd hTe using htree
  obtain ⟨κ, b, hrec⟩ := recenter σ pos hmono hpos
  set y : (Fin n' → alternatingGroup (Fin 5)) → Fin n' → alternatingGroup (Fin 5) :=
    fun z i => (κ i)⁻¹ * z i * κ i with hy
  set Ψ : (Fin n' → alternatingGroup (Fin 5)) → Fin n → alternatingGroup (Fin 5) :=
    fun z => subst σ (y z) with hΨ
  have hprod : ∀ z, (List.ofFn (Ψ z)).prod = (List.ofFn z).prod * b := hrec
  have hσcard : Fintype.card (alternatingGroup (Fin 5)) = 60 := card_A5
  -- decompose every input wire
  have hdec : ∀ e : Fin Γ.nIW, ∃ l : List ((Fin n' → alternatingGroup (Fin 5)) → ZMod m),
      (∀ z, Γ.iwFn e (Ψ z) = (l.map (fun φ => φ z)).sum) ∧ l.length ≤ 60 ^ t + 1 ∧
      ∀ φ ∈ l, ∃ P : Finset (Fin n'), P.card ≤ t ∧
        ∀ z z' : Fin n' → alternatingGroup (Fin 5), (∀ p ∈ P, z p = z' p) → φ z = φ z' := by
    intro e
    rcases hread e with ⟨p, φ, hφ⟩ | ⟨g, ψ, hψ⟩
    · refine ⟨[fun z => Γ.iwFn e (Ψ z)], fun z => by simp, by simp, ?_⟩
      intro φ' hφ'
      rw [List.mem_singleton] at hφ'
      subst hφ'
      cases hp : σ p with
      | inl a =>
        refine ⟨∅, by simp, fun z z' _ => ?_⟩
        simp only [hφ, hΨ, subst, hp, Sum.elim_inl, id]
      | inr i =>
        refine ⟨{i}, by simpa using ht, fun z z' hz => ?_⟩
        simp only [hφ, hΨ, subst, hp, Sum.elim_inr, hy]
        rw [hz i (Finset.mem_singleton_self i)]
    · set tms := (T g).terms (fun _ => none) with htms
      refine ⟨(fun _ => ψ false) :: tms.map (fun tm => fun z =>
        if Term.holds tm (y z) then ψ true - ψ false else 0), ?_, ?_, ?_⟩
      · intro z
        rw [hψ, hΨ]
        simp only
        rw [← hTe g (y z)]
        simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        have h1 : (tms.map (fun tm => if Term.holds tm (y z) then ψ true - ψ false else 0)).sum
            = (ψ true - ψ false) *
              (tms.map (fun tm => if Term.holds tm (y z) then (1 : ZMod m) else 0)).sum := by
          rw [← List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro tm _
          split_ifs <;> simp
        rw [h1, htms, LTree.terms_sum, fill_none]
        cases (T g).eval (y z) <;> simp
      · simp only [List.length_cons, List.length_map]
        have h1 := LTree.terms_length (T g) (fun _ => none)
        rw [hσcard, ← htms] at h1
        have h2 : 60 ^ (T g).depth ≤ 60 ^ t :=
          Nat.pow_le_pow_right (by norm_num) (hTd g).le
        omega
      · intro φ hφ
        rcases List.mem_cons.1 hφ with rfl | hφ
        · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
        · obtain ⟨tm, htm, rfl⟩ := List.mem_map.1 hφ
          obtain ⟨hlen, -, -⟩ := LTree.terms_spec (T g) _ tm htm
          refine ⟨(tm.map Prod.fst).toFinset, ?_, fun z z' hz => ?_⟩
          · refine (List.toFinset_card_le _).trans ?_
            rw [List.length_map]
            have := hTd g
            omega
          · have : Term.holds tm (y z) ↔ Term.holds tm (y z') := by
              unfold Term.holds
              apply forall_congr'
              intro x
              apply imp_congr_right
              intro hx
              have := hz x.1 (List.mem_toFinset.2 (List.mem_map_of_mem hx))
              simp only [hy, this]
            simp only [this]
  choose comps hc1 hc2 hc3 using hdec
  obtain ⟨Γ', hout', hwires', hfn'⟩ := exists_split (Γ.comap Ψ) comps (fun e ω => hc1 e ω)
  refine ⟨b, Γ', ?_, ?_, ?_⟩
  · intro e'
    obtain ⟨e, he⟩ := hfn' e'
    exact hc3 e _ he
  · intro z
    rw [hout', GCircuit.comap_out, hout, hprod]
  · rw [hwires']
    have h1 : ∑ e, (comps e).length ≤ Γ.nIW * (60 ^ t + 1) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin Γ.nIW))
        (fun e => (comps e).length) (60 ^ t + 1) (fun e _ => hc2 e)
      simpa using this
    have h2 : (Γ.comap Ψ).nBW = Γ.nBW := rfl
    have h3 : (Γ.comap Ψ).nMW = Γ.nMW := rfl
    have h4 : (60 ^ t + 1) * Γ.wires
        = Γ.nIW * (60 ^ t + 1) + 60 ^ t * (Γ.nBW + Γ.nMW) + (Γ.nBW + Γ.nMW) := by
      unfold GCircuit.wires; ring
    have h5 : (∑ e : Fin (Γ.comap Ψ).nIW, (comps e).length) = ∑ e : Fin Γ.nIW, (comps e).length :=
      rfl
    rw [h4, h2, h3, h5]
    have : 0 ≤ 60 ^ t * (Γ.nBW + Γ.nMW) := Nat.zero_le _
    omega

/-- **Theorem 12.**  Let `m ≥ 2`.  There is `n₀` (the threshold of Theorem 2,
`headline_local_uniform`) such that the following holds for all `n`, `D ≥ 1`, `t ≥ 1`.  Let `C`
be a circuit of `S ≥ 1` AND and OR gates of unbounded fan-in with levels below `D`, whose inputs
are arbitrary predicates of single letters of `w ∈ A₅ⁿ`.  Let `ω = ⌈log₂ (4S)⌉`, let `A ≥ 2` be
a natural number with `2 S ≤ A ^ t` (for instance `⌈(2S) ^ (1/t)⌉`, see `theorem12_ceil`), and
`n' = ⌊n / ((16 · 60² · ω) ^ (D - 1) · 8 · 60² · ω · A)⌋`.  If `n' ≥ n₀` and
`2 ^ 17 · 576 ^ t ≤ n'`, then every depth-three circuit `Γ` over `ZMod m` whose input wires each
read one source (a letter or a gate of `C`) and which computes a nonconstant function of the
product of `w` has at least
`n'² / (16384 · 96 ^ α · 12 ⌈log₂ m⌉ t² 1440 ^ t · (log₂ n') ^ α)` wires. -/
theorem theorem12 (m : ℕ) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, ∀ (n D t A : ℕ) (C : AOCircuit n (alternatingGroup (Fin 5))),
      1 ≤ D → 1 ≤ C.S → 1 ≤ t → 2 ≤ A → 2 * C.S ≤ A ^ t → (∀ g, C.level g < D) →
      ∀ n' : ℕ, n' = n / ((16 * 60 ^ 2 * Nat.clog 2 (4 * C.S)) ^ (D - 1) *
          (8 * 60 ^ 2 * Nat.clog 2 (4 * C.S) * A)) →
      n₀ ≤ n' → 2 ^ 17 * 576 ^ t ≤ n' →
      ∀ f : alternatingGroup (Fin 5) → Bool, (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), ReadsSources Γ C →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        (n' : ℝ) ^ 2 / (16384 * (96:ℝ) ^ alpha *
            ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) * (Real.logb 2 n') ^ alpha)
          ≤ (Γ.wires : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := headline_local_uniform m hm
  refine ⟨n₀, ?_⟩
  intro n D t A C hD hS ht hA hAt hlev n' hn' hn₀' h576 f hf Γ hread hout
  obtain ⟨b, Γ', hloc, hout', hwires⟩ :=
    exists_local_circuit C D t A n' hD hS ht hA hAt hlev hn' f Γ hread hout
  have hf' : ∃ g g', (fun x => f (x * b)) g ≠ (fun x => f (x * b)) g' := by
    obtain ⟨g, g', hgg⟩ := hf
    exact ⟨g * b⁻¹, g' * b⁻¹, by simpa using hgg⟩
  have hmain := hn₀ n' hn₀' t ht h576 (fun x => f (x * b)) hf' Γ' hloc hout'
  have hℓ : 1 ≤ localConst m t := localConst_pos hm ht
  have hB := localConst_mul_le m t hm
  have hn'big : (2:ℝ) ^ 17 ≤ n' := by
    have : 2 ^ 17 ≤ n' := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h576
    exact_mod_cast this
  have hlog : 0 < Real.logb 2 n' :=
    Real.logb_pos (by norm_num) (by linarith [show (1:ℝ) < 2 ^ 17 by norm_num])
  have hLg : 0 < (Real.logb 2 n') ^ alpha := Real.rpow_pos_of_pos hlog _
  have hX : 0 < 16384 * (96:ℝ) ^ alpha := by positivity
  have hℓr : (1:ℝ) ≤ (localConst m t : ℕ) := by exact_mod_cast hℓ
  have hXℓ : 0 < 16384 * (96:ℝ) ^ alpha * (localConst m t : ℕ) := by positivity
  have hW : (Γ'.wires : ℝ) ≤ ((60 ^ t + 1 : ℕ) : ℝ) * (Γ.wires : ℝ) := by exact_mod_cast hwires
  have hBr : ((localConst m t * (60 ^ t + 1) : ℕ) : ℝ)
      ≤ ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) := by exact_mod_cast hB
  have hBpos : (0:ℝ) < ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) := by
    refine lt_of_lt_of_le ?_ hBr
    have : 0 < localConst m t * (60 ^ t + 1) := Nat.mul_pos hℓ (by positivity)
    exact_mod_cast this
  have h1 := hmain.trans hW
  rw [div_le_iff₀ hLg, one_div, inv_mul_le_iff₀ hXℓ] at h1
  rw [div_le_iff₀ (by positivity)]
  have hWnn : (0:ℝ) ≤ Γ.wires := Nat.cast_nonneg _
  calc (n' : ℝ) ^ 2
      ≤ 16384 * (96:ℝ) ^ alpha * (localConst m t : ℕ) *
          (((60 ^ t + 1 : ℕ) : ℝ) * (Γ.wires : ℝ) * (Real.logb 2 n') ^ alpha) := h1
    _ = ((localConst m t * (60 ^ t + 1) : ℕ) : ℝ) *
          (16384 * (96:ℝ) ^ alpha * (Γ.wires : ℝ) * (Real.logb 2 n') ^ alpha) := by
        push_cast; ring
    _ ≤ ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) *
          (16384 * (96:ℝ) ^ alpha * (Γ.wires : ℝ) * (Real.logb 2 n') ^ alpha) :=
        mul_le_mul_of_nonneg_right hBr (by positivity)
    _ = (Γ.wires : ℝ) * (16384 * (96:ℝ) ^ alpha *
          ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) * (Real.logb 2 n') ^ alpha) := by
        ring

/-- **Theorem 12 with the paper's `A = ⌈(2S) ^ (1/t)⌉`.** -/
theorem theorem12_ceil (m : ℕ) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, ∀ (n D t : ℕ) (C : AOCircuit n (alternatingGroup (Fin 5))),
      1 ≤ D → 1 ≤ C.S → 1 ≤ t → (∀ g, C.level g < D) →
      ∀ n' : ℕ, n' = n / ((16 * 60 ^ 2 * Nat.clog 2 (4 * C.S)) ^ (D - 1) *
          (8 * 60 ^ 2 * Nat.clog 2 (4 * C.S) *
            ⌈((2 * C.S : ℕ) : ℝ) ^ ((1 : ℝ) / t)⌉₊)) →
      n₀ ≤ n' → 2 ^ 17 * 576 ^ t ≤ n' →
      ∀ f : alternatingGroup (Fin 5) → Bool, (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), ReadsSources Γ C →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        (n' : ℝ) ^ 2 / (16384 * (96:ℝ) ^ alpha *
            ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) * (Real.logb 2 n') ^ alpha)
          ≤ (Γ.wires : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := theorem12 m hm
  refine ⟨n₀, ?_⟩
  intro n D t C hD hS ht hlev n' hn'
  obtain ⟨hA, hAt⟩ := ceil_root_spec C.S t hS ht
  exact hn₀ n D t _ C hD hS ht hA hAt hlev n' hn'

end Switching
end DepthThree

#print axioms DepthThree.Switching.switching_lemma
#print axioms DepthThree.Switching.switching_lemma'
#print axioms DepthThree.Switching.theorem12
#print axioms DepthThree.Switching.theorem12_ceil
