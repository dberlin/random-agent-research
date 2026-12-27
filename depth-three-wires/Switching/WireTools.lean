import Mathlib
import Uniform

/-!
# Tools for the switching argument

* `exists_split`: an input wire whose value is a sum of functions can be replaced by one wire per
  summand, without changing the circuit's output.
* `recenter`: a word with constants and variables equals the product of the variables (each
  replaced by a conjugate) times a constant.
* Arithmetic: `localConst_mul_le`, `card_A5`, `ceil_root_spec`.
-/

namespace DepthThree
namespace Switching

/-! ### Wire splitting -/

private theorem sum_split {m : ℕ} {Ω : Type} {k : ℕ} (f : Fin k → Ω → ZMod m)
    (comps : Fin k → List (Ω → ZMod m))
    (hsum : ∀ e ω, f e ω = ((comps e).map (fun φ => φ ω)).sum)
    (P : Fin k → Prop) [DecidablePred P] (ω : Ω) :
    (∑ e' : Fin (∑ e, (comps e).length),
        if P (finSigmaFinEquiv.symm e').1 then
          (comps (finSigmaFinEquiv.symm e').1).get (finSigmaFinEquiv.symm e').2 ω else 0)
      = ∑ e, if P e then f e ω else 0 := by
  refine (Equiv.sum_comp (finSigmaFinEquiv (n := fun e => (comps e).length)).symm
    (fun s => if P s.1 then (comps s.1).get s.2 ω else 0)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases hP : P e
  · simp only [hP, ite_true]
    rw [hsum e ω]
    exact Fin.sum_univ_fun_getElem (comps e) (fun φ => φ ω)
  · simp [hP]

/-- Split every input wire into one wire per summand of a decomposition of its value. -/
theorem exists_split {m : ℕ} {Ω : Type} (Γ : GCircuit m Ω)
    (comps : Fin Γ.nIW → List (Ω → ZMod m))
    (hsum : ∀ e ω, Γ.iwFn e ω = ((comps e).map (fun φ => φ ω)).sum) :
    ∃ Γ' : GCircuit m Ω, (∀ ω, Γ'.out ω = Γ.out ω) ∧
      Γ'.wires = (∑ e, (comps e).length) + Γ.nBW + Γ.nMW ∧
      (∀ e' : Fin Γ'.nIW, ∃ e, Γ'.iwFn e' ∈ comps e) := by
  classical
  let Γ' : GCircuit m Ω :=
    { nB := Γ.nB
      nM := Γ.nM
      nIW := ∑ e, (comps e).length
      nBW := Γ.nBW
      nMW := Γ.nMW
      iwDst := fun e' => Γ.iwDst (finSigmaFinEquiv.symm e').1
      iwFn := fun e' => (comps (finSigmaFinEquiv.symm e').1).get (finSigmaFinEquiv.symm e').2
      bwSrc := Γ.bwSrc
      bwDst := Γ.bwDst
      bwFn := Γ.bwFn
      mwSrc := Γ.mwSrc
      mwFn := Γ.mwFn
      offset := Γ.offset
      negate := Γ.negate }
  have hbot : ∀ ω j, Γ'.botRes ω j = Γ.botRes ω j := fun ω j =>
    sum_split Γ.iwFn comps hsum (fun e => Γ.iwDst e = Sum.inl j) ω
  have hmid : ∀ ω v, Γ'.midRes ω v = Γ.midRes ω v := by
    intro ω v
    have h1 := sum_split Γ.iwFn comps hsum (fun e => Γ.iwDst e = Sum.inr (Sum.inl v)) ω
    show _ + (∑ e : Fin Γ.nBW,
      if Γ.bwDst e = Sum.inl v then Γ.bwFn e (Γ'.botRes ω (Γ.bwSrc e)) else 0) = _
    simp only [hbot]
    exact congrArg (· + _) h1
  have hlow : ∀ ω, Γ'.topLow ω = Γ.topLow ω := by
    intro ω
    have h1 := sum_split Γ.iwFn comps hsum (fun e => Γ.iwDst e = Sum.inr (Sum.inr ())) ω
    show _ + (∑ e : Fin Γ.nBW,
      if Γ.bwDst e = Sum.inr () then Γ.bwFn e (Γ'.botRes ω (Γ.bwSrc e)) else 0) + Γ.offset = _
    simp only [hbot]
    exact congrArg (· + _ + _) h1
  have htop : ∀ ω, Γ'.topRes ω = Γ.topRes ω := by
    intro ω
    show Γ'.topLow ω + ∑ e : Fin Γ.nMW, Γ.mwFn e (Γ'.midRes ω (Γ.mwSrc e)) = _
    simp only [hlow, hmid]
    rfl
  refine ⟨Γ', fun ω => ?_, rfl, fun e' => ⟨(finSigmaFinEquiv.symm e').1, List.get_mem _ _⟩⟩
  show xor Γ.negate (decide (Γ'.topRes ω ≠ 0)) = _
  rw [htop]
  rfl

/-! ### Re-centering -/

private theorem prod_recenter_list {G I : Type} [Group G] (κ : I → G) (z : I → G) :
    ∀ l : List (G ⊕ I),
      (∀ l₁ i l₂, l = l₁ ++ Sum.inr i :: l₂ → κ i = (l₁.filterMap Sum.getLeft?).prod) →
      (l.map (Sum.elim id (fun i => (κ i)⁻¹ * z i * κ i))).prod
        = ((l.filterMap Sum.getRight?).map z).prod * (l.filterMap Sum.getLeft?).prod := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l a ih =>
    intro h
    have ih' := ih (fun l₁ i l₂ hl => h l₁ i (l₂ ++ [a]) (by rw [hl]; simp))
    rw [List.map_append, List.prod_append, ih']
    cases a with
    | inl g => simp [List.filterMap_append, List.filterMap_cons, mul_assoc]
    | inr i =>
      have hκ := h l i [] rfl
      simp [List.filterMap_append, List.filterMap_cons, hκ, mul_assoc]

private theorem filterMap_getRight_ofFn {G : Type} {n n' : ℕ} (σ : Fin n → G ⊕ Fin n')
    (pos : Fin n' → Fin n) (hpos : StrictMono pos)
    (hσ : ∀ p i, σ p = Sum.inr i ↔ p = pos i) :
    (List.ofFn σ).filterMap Sum.getRight? = List.finRange n' := by
  have hget : ∀ p i, (σ p).getRight? = some i ↔ σ p = Sum.inr i := by
    intro p i
    cases σ p <;> simp
  rw [List.ofFn_eq_map, List.filterMap_map]
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (List.sortedLT_finRange n').pairwise ?_
  · refine List.Pairwise.filterMap _ ?_ (List.sortedLT_finRange n).pairwise
    intro a a' haa b hb b' hb'
    have h1 := (hσ a b).1 ((hget a b).1 hb)
    have h2 := (hσ a' b').1 ((hget a' b').1 hb')
    rw [h1, h2] at haa
    exact hpos.lt_iff_lt.1 haa
  · intro i
    simp only [List.mem_finRange, iff_true, List.mem_filterMap, true_and]
    exact ⟨pos i, (hget _ _).2 ((hσ _ _).2 rfl)⟩

/-- A word whose letters are constants or variables, each variable occurring exactly once and in
increasing order, equals the product of the variables times a constant, after conjugating each
variable by a fixed element. -/
theorem recenter {G : Type} [Group G] {n n' : ℕ} (σ : Fin n → G ⊕ Fin n')
    (pos : Fin n' → Fin n) (hpos : StrictMono pos)
    (hσ : ∀ p i, σ p = Sum.inr i ↔ p = pos i) :
    ∃ (κ : Fin n' → G) (b : G), ∀ z : Fin n' → G,
      (List.ofFn (fun p => Sum.elim id (fun i => (κ i)⁻¹ * z i * κ i) (σ p))).prod
        = (List.ofFn z).prod * b := by
  refine ⟨fun i => (((List.ofFn σ).take (pos i)).filterMap Sum.getLeft?).prod,
    ((List.ofFn σ).filterMap Sum.getLeft?).prod, fun z => ?_⟩
  have key := prod_recenter_list
    (fun i => (((List.ofFn σ).take (pos i)).filterMap Sum.getLeft?).prod) z (List.ofFn σ) ?_
  · rw [filterMap_getRight_ofFn σ pos hpos hσ, List.map_ofFn] at key
    rw [List.ofFn_eq_map (f := z)]
    exact key
  · intro l₁ i l₂ hl
    have hlen : l₁.length < n := by
      have := congrArg List.length hl
      simp at this
      omega
    have hval : σ ⟨l₁.length, hlen⟩ = Sum.inr i := by
      have h1 : (List.ofFn σ)[l₁.length]'(by simpa using hlen) = σ ⟨l₁.length, hlen⟩ := by simp
      rw [← h1]
      simp [hl]
    have hp := (hσ _ _).1 hval
    show (((List.ofFn σ).take (pos i)).filterMap Sum.getLeft?).prod = _
    rw [← hp, hl]
    simp

/-! ### Arithmetic -/

theorem localConst_mul_le (m t : ℕ) (hm : 2 ≤ m) :
    localConst m t * (60 ^ t + 1) ≤ 12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [localConst]
  have hc : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  have h1 : Nat.clog 2 m * (t + 1) + t ≤ 3 * Nat.clog 2 m * t := by nlinarith
  have h2 : pell t ≤ 3 ^ t := pell_le_three_pow t
  have h3 : 60 ^ t + 1 ≤ 2 * 60 ^ t := by
    have : 1 ≤ 60 ^ t := Nat.one_le_pow _ _ (by norm_num)
    omega
  unfold localConst
  calc 4 ^ t * (Nat.clog 2 m * (t + 1) + t) * t * (2 * (pell t * 2 ^ t)) * (60 ^ t + 1)
      ≤ 4 ^ t * (3 * Nat.clog 2 m * t) * t * (2 * (3 ^ t * 2 ^ t)) * (2 * 60 ^ t) := by gcongr
    _ = 12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t := by
        rw [show (1440 : ℕ) = 4 * 3 * 2 * 60 by norm_num, mul_pow, mul_pow, mul_pow]
        ring

theorem card_A5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have h := two_mul_card_alternatingGroup (α := Fin 5)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  have : Nat.factorial 5 = 120 := by decide
  omega

theorem ceil_root_spec (S t : ℕ) (hS : 1 ≤ S) (ht : 1 ≤ t) :
    2 ≤ ⌈((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t)⌉₊ ∧
      2 * S ≤ ⌈((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t)⌉₊ ^ t := by
  set x : ℝ := ((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hxt : x ^ t = ((2 * S : ℕ) : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
      inv_mul_cancel₀ ht0, Real.rpow_one]
  have hle : x ^ t ≤ ((⌈x⌉₊ : ℕ) : ℝ) ^ t := pow_le_pow_left₀ hx0 (Nat.le_ceil x) t
  have hpow : 2 * S ≤ ⌈x⌉₊ ^ t := by
    rw [hxt] at hle
    exact_mod_cast hle
  refine ⟨?_, hpow⟩
  by_contra hlt
  have hA : ⌈x⌉₊ ≤ 1 := by omega
  have : ⌈x⌉₊ ^ t ≤ 1 ^ t := Nat.pow_le_pow_left hA t
  rw [one_pow] at this
  omega

end Switching
end DepthThree

#print axioms DepthThree.Switching.exists_split
#print axioms DepthThree.Switching.recenter
#print axioms DepthThree.Switching.localConst_mul_le
#print axioms DepthThree.Switching.card_A5
#print axioms DepthThree.Switching.ceil_root_spec
