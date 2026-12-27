module

public import LookupStatements

/-!
# Exact range of the input sum (converse to Lemma 3)

Every multilinear polynomial modulo `p^E` in the formal layer-two bits whose coefficients obey
Lemma 3's profile (a coefficient of valuation `s < E` sits in degree at most
`T_{d-1} + s L_{d-1}`) is the affine sum entering the output gate of some upper circuit with
the given layer moduli. This is a statement before the output predicate, with unrestricted
upper wires.
-/

@[expose] public section

namespace PrimeLookup

open Finset
open scoped Classical

noncomputable section

variable {p : ℕ} {α : Type}

theorem residueBit_toNat (q : ℕ) {ι : Type} (S : Finset ι) (f : ι → (α → Bool) → Bool)
    (x : α → Bool) :
    ((residueBit q S f x).toNat : ℤ) = lastResidue q (∑ i ∈ S, (f i x).toNat) := by
  unfold residueBit lastResidue
  rw [← Nat.cast_sum, ZMod.val_natCast]
  split <;> simp_all

/-- Padding a formal input by the constant one. -/
theorem UpperSignal.fill {es : List ℕ+} {f : (Option α → Bool) → Bool}
    (h : UpperSignal p (Option α) es f) :
    UpperSignal p α es (fun x => f (fun o => o.elim true x)) := by
  induction h with
  | input i =>
    cases i with
    | none => exact .constant [] true
    | some i => exact .input i
  | constant es b => exact .constant es b
  | compl _ ih => exact .compl ih
  | skip a _ ih => exact .skip a ih
  | gate a g w S c f _ ih =>
    exact .gate a g w S c (fun j x => f j (fun o => o.elim true x)) ih

/-- Solving `k d ≡ β (mod p^E)` when `d` has valuation exactly `s` and `p^s ∣ β`. -/
theorem coeff_solve (hp : p.Prime) {d β : ℤ} {s : ℕ} (E : ℕ) (hd : (p : ℤ) ^ s ∣ d)
    (hnd : ¬ (p : ℤ) ^ (s + 1) ∣ d) (hβ : (p : ℤ) ^ s ∣ β) :
    ∃ k : ℤ, k * d ≡ β [ZMOD (p : ℤ) ^ E] := by
  obtain ⟨u, rfl⟩ := hd
  obtain ⟨β', rfl⟩ := hβ
  have hu : ¬ (p : ℤ) ∣ u := by
    intro h
    exact hnd (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have hcop : IsCoprime (p : ℤ) u := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
    exact mt Int.natCast_dvd.mpr hu
  obtain ⟨l, k, hbez⟩ := hcop.pow_left (m := E)
  refine ⟨k * β', ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨(p : ℤ) ^ s * β' * l, by linear_combination (-(p : ℤ) ^ s * β') * hbez⟩

/-- One monomial: the alternating subset gadget on `q - 1 + s φ(q)` group conjunctions,
padded with ones, realizes `β ∏_{i ∈ R} x_i` modulo `p^E` whenever `p^s ∣ β` and
`|R| ≤ T_{d-1} + s L_{d-1}`. -/
theorem monomial_gadget [Fintype α] (hp : p.Prime) (a : ℕ+) (es : List ℕ+) (s E : ℕ)
    (R : Finset α) (hR : R.card ≤ upperT p (a :: es) + s * upperL p (a :: es)) (β : ℤ)
    (hβ : (p : ℤ) ^ s ∣ β) :
    ∃ (wt : ProductTerm p a s → ℤ) (f : ProductTerm p a s → (α → Bool) → Bool),
      (∀ T, UpperSignal p α (a :: es) (f T)) ∧
      ∀ x, (∑ T, wt T * (f T x).toNat) ≡ β * ∏ i ∈ R, ((x i).toNat : ℤ) [ZMOD (p : ℤ) ^ E] := by
  set n := productGroups p a s
  set m := upperT p es
  have hcard : Fintype.card R ≤ Fintype.card (Fin n × Fin m) := by
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    refine hR.trans (le_of_eq ?_)
    simp only [n, m, productGroups, upperT, upperL]
    ring
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let z : Fin n × Fin m → Option α := fun c =>
    if h : ∃ r : R, emb r = c then some (h.choose : R).val else none
  have hz : ∀ r : R, z (emb r) = some r.val := by
    intro r
    have h : ∃ r' : R, emb r' = emb r := ⟨r, rfl⟩
    simp only [z, h, dite_true]
    rw [emb.injective h.choose_spec]
  have hz' : ∀ c, c ∉ univ.map emb → z c = none := by
    intro c hc
    have h : ¬ ∃ r : R, emb r = c := by
      rintro ⟨r, rfl⟩
      exact hc (mem_map_of_mem _ (mem_univ r))
    simp only [z, h, dite_false]
  choose g hg hv using fun j : Fin n => conjunctionTree hp es (fun l => z (j, l))
  obtain ⟨-, hd, hnd⟩ := (lemma2.{0} hp a.pos).2 s
  obtain ⟨k, hk⟩ := coeff_solve hp E hd hnd hβ
  let q := p ^ (a : ℕ)
  let fill : (α → Bool) → Option α → Bool := fun x o => o.elim true x
  let f : ProductTerm p a s → (α → Bool) → Bool := fun T x => residueBit q T g (fill x)
  refine ⟨fun T => k * (-1 : ℤ) ^ (n - T.card), f, fun T => ?_, fun x => ?_⟩
  · exact (ResidueTree.gate a T g (groupWires p es) (fun j _ => hg j)).signal.fill
  have hprod : ∏ j, ((g j (fill x)).toNat : ℤ) = ∏ i ∈ R, ((x i).toNat : ℤ) := by
    simp only [hv]
    rw [← Fintype.prod_prod_type (fun c : Fin n × Fin m => ((fill x (z c)).toNat : ℤ))]
    rw [← Finset.prod_subset (subset_univ (univ.map emb)) (fun c _ hc => by
      simp [hz' c hc, fill])]
    rw [Finset.prod_map]
    simp only [hz, fill, Option.elim_some]
    exact Finset.prod_coe_sort R (fun i => ((x i).toNat : ℤ))
  have hsum : (∑ T : ProductTerm p a s, k * (-1 : ℤ) ^ (n - T.card) * (f T x).toNat) =
      k * mixedCoeff (lastResidue q) (fun j => (g j (fill x)).toNat) univ 0 := by
    rw [mixedCoeff, mul_sum, powerset_univ]
    refine sum_congr rfl fun T _ => ?_
    simp only [f, residueBit_toNat, zero_add, card_univ, Fintype.card_fin]
    ring
  rw [hsum, mixedCoeff_bits, card_univ, Fintype.card_fin, hprod, ← mul_assoc]
  exact hk.mul_right _

/-- **Exact range of the input sum.** Every integer multilinear polynomial in the formal
layer-two bits obeying Lemma 3's profile modulo `p^E` is congruent modulo `p^E`, on all
inputs, to the affine sum `∑ wt_j f_j` entering the output of an upper circuit whose layers
have moduli `p^{es}` (listed from layer `d-1` down to layer 3; `es = []` means no upper
layer, where the profile allows only affine polynomials). -/
theorem converse_profile (hp : p.Prime) (es : List ℕ+) (E : ℕ) [Fintype α]
    (β : Finset α → ℤ)
    (hβ : ∀ R s, s < E → upperT p es + s * upperL p es < R.card →
      (p : ℤ) ^ (s + 1) ∣ β R) :
    ∃ (ι : Type) (wt : ι → ℤ) (S : Finset ι) (f : ι → (α → Bool) → Bool),
      (∀ j ∈ S, UpperSignal p α es (f j)) ∧
      ∀ x, (∑ j ∈ S, wt j * (f j x).toNat) ≡
        ∑ R, β R * ∏ i ∈ R, ((x i).toNat : ℤ) [ZMOD (p : ℤ) ^ E] := by
  have per : ∀ R : Finset α, ∃ (κ : Type) (_ : Fintype κ) (wt : κ → ℤ)
      (f : κ → (α → Bool) → Bool), (∀ T, UpperSignal p α es (f T)) ∧
      ∀ x, (∑ T, wt T * (f T x).toNat) ≡ β R * ∏ i ∈ R, ((x i).toNat : ℤ)
        [ZMOD (p : ℤ) ^ E] := by
    intro R
    by_cases h0 : (p : ℤ) ^ E ∣ β R
    · refine ⟨Empty, inferInstance, fun _ => 0, fun _ _ => false, fun T => T.elim, fun x => ?_⟩
      simp only [univ_eq_empty, sum_empty]
      exact (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h0 _)).symm
    have hne : β R ≠ 0 := fun h => h0 (h ▸ dvd_zero _)
    have hp' : Fact p.Prime := ⟨hp⟩
    set s := padicValInt p (β R)
    have hs : (p : ℤ) ^ s ∣ β R := padicValInt_dvd (β R)
    have hns : ¬ (p : ℤ) ^ (s + 1) ∣ β R := by
      rw [padicValInt_dvd_iff]
      push Not
      exact ⟨hne, Nat.lt_succ_self s⟩
    have hsE : s < E := by
      by_contra h
      exact h0 ((pow_dvd_pow _ (not_lt.mp h)).trans hs)
    have hR : R.card ≤ upperT p es + s * upperL p es := by
      by_contra h
      exact hns (hβ R s hsE (not_le.mp h))
    cases es with
    | cons a es =>
      obtain ⟨wt, f, hf, hsum⟩ := monomial_gadget hp a es s E R hR (β R) hs
      exact ⟨ProductTerm p a s, inferInstance, wt, f, hf, hsum⟩
    | nil =>
      simp only [upperT, upperL, mul_zero, add_zero] at hR
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with h | h
      · rw [card_eq_zero] at h
        subst h
        refine ⟨Unit, inferInstance, fun _ => β ∅, fun _ _ => true,
          fun _ => .constant [] true, fun x => ?_⟩
        simp
      · obtain ⟨i, rfl⟩ := card_eq_one.mp h
        refine ⟨Unit, inferInstance, fun _ => β {i}, fun _ x => x i,
          fun _ => .input i, fun x => ?_⟩
        simp
  choose κ hκ wt f hf hsum using per
  refine ⟨Σ R, κ R, fun j => wt j.1 j.2, univ, fun j => f j.1 j.2,
    fun j _ => hf j.1 j.2, fun x => ?_⟩
  rw [Fintype.sum_sigma]
  exact Int.ModEq.sum fun R _ => hsum R x

end

end PrimeLookup
