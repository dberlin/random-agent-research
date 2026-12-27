module

public import Mathlib
public import CutDef
public import Rank
public import Pfaffian
public import PfDefs
public import PfRim
public import PfaffianCount
public import PfUpper
public import PfStrips
public import Entropy

@[expose] public section

/-!
# The exact formula `(pfexact)` and the prescribed-cut upper bounds (Theorem `th:pf`)

Vertices are `Fin n` (0-indexed), `D = [0, d)`, `[M] = [0, M)`.

* `starE n d`: the edges meeting `[0, d)` (smaller endpoint `< d`); `S_d` is its coordinate space.
* `cliqueE n M`: the edges inside `[0, M)`; `K_M` is its coordinate space.
* `pfExact M d = ∑_{t ≤ d, t ≡ d (2)} binom(M, t)`.

**Equation `(pfexact)`.**  For even `n, M, d` with `d ≤ M ≤ n`:
* `pfexact_upper` (over an infinite field): `R(S_d, K_M) ≤ pfExact M d`;
* `pfexact_lower` (over any field): `R(S_d, K_M) ≥ pfExact M d`.

*Upper bound.*  The paper uses a Schur complement on a nonempty open set of shifts and extends to
all shifts because minors are polynomials in the shift.  We follow this route with a
one-parameter family.  For a shift `Z` whose tail block (vertices `≥ M`) is invertible (more
precisely: there is an invertible matrix `W` agreeing with `altMat Z` on the tail block and
vanishing across `[M] | tail`), a congruence by a constant unipotent matrix (a product of
transvections, `pfaff_unipotent`) clears the block between `[d, M)` and the tail
(`sep_generic`).  After that, writing the matrix as `P + Q` with `P` the star-variable part
(supported on edges meeting `D`, including the constants on `D × tail`) and `Q` the rest (block
diagonal for `[M] | tail`), the sum formula `pfaff_add` grouped by `I ∩ [M]` gives one separated
product per even `I₀ ⊆ [M]` with `|I₀ \ D| ≤ |I₀ ∩ D|` (`sep_split`).  For an arbitrary shift
`Z`, the shifts `Z + s J` (`J` the unit pairs `{2k, 2k+1}`) satisfy the hypothesis for all `s`
outside the roots of a monic characteristic polynomial, and `sep_map_eval_zero'` passes to
`s = 0`.  The number of such `I₀` is `pfExact M d` by toggling `D` (`pfCnt_eq`).

*Lower bound.*  Lemma `le:rim` (`card_le_of_admissible`) with `c = d`, `r = M - d`, star first:
the admissible indices are the `(A, S)` with `|S| ≤ |A|` and `|A| + |S|` even.

**Prescribed cuts** (Theorem `th:pf` (A), upper bounds): `prescribed_cut_upper` and
`half_cut_upper`.  See the section docstring there for the (purely combinatorial) argument.
-/

namespace DetOrbit

open MvPolynomial Finset
open scoped Matrix

/-! ### Generalities -/

section General

variable {K : Type*} [Field K] {σ : Type*}

/-- A sum over a finset of separated products is separated with width the size of the finset. -/
theorem sep_of_sum {S : Set σ} {ι : Type*} (s : Finset ι) (f h : ι → MvPolynomial σ K)
    (hf : ∀ i ∈ s, f i ∈ supported K S) (hh : ∀ i ∈ s, h i ∈ supported K Sᶜ) :
    Sep S (∑ i ∈ s, f i * h i) s.card := by
  refine ⟨fun k => f (s.equivFin.symm k), fun k => h (s.equivFin.symm k),
    fun k => hf _ (s.equivFin.symm k).2, fun k => hh _ (s.equivFin.symm k).2, ?_⟩
  rw [← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp s.equivFin.symm (fun x : s => f x * h x)).symm

variable {n : ℕ}

/-- A Pfaffian whose relevant entries lie in a subalgebra lies in it. -/
theorem pfaff_mem {R : Type*} [CommRing R] [Algebra K R] (Sub : Subalgebra K R)
    {A : Matrix (Fin n) (Fin n) R} {S : Finset (Fin n)}
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → A a b ∈ Sub) : pfaff A S ∈ Sub := by
  unfold pfaff
  refine Subalgebra.sum_mem _ fun M hM => ?_
  rw [mem_pms] at hM
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
    (Subalgebra.prod_mem _ fun e he => h _ (hM.fst_mem he) _ (hM.snd_mem he) (hM.lt he))

/-- **Pigeonhole for matchings.**  If `A` vanishes on all edges with both endpoints outside the
set `{v | p v}`, and `I` has more vertices outside than inside, then `pfaff A I = 0`. -/
theorem pfaff_eq_zero_of_many_out {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (p : Fin n → Prop) [DecidablePred p] (hA : ∀ a b, a < b → ¬ p a → ¬ p b → A a b = 0)
    {I : Finset (Fin n)} (hI : (I.filter p).card < (I.filter fun v => ¬ p v).card) :
    pfaff A I = 0 := by
  unfold pfaff
  refine sum_eq_zero fun M hM => ?_
  rw [mem_pms] at hM
  by_cases hex : ∃ e ∈ M, ¬ p e.1 ∧ ¬ p e.2
  · obtain ⟨e, he, h1, h2⟩ := hex
    rw [prod_eq_zero he (hA _ _ (hM.lt he) h1 h2), mul_zero]
  · exfalso
    push Not at hex
    have hcard := card_eq_two_mul hM
    have hsplit := card_filter_add_card_filter_not (s := I) p
    have hout : (I.filter fun v => ¬ p v).card ≤ M.card := by
      have hsub : I.filter (fun v => ¬ p v) ⊆
          M.biUnion (fun e => ({e.1, e.2} : Finset (Fin n)).filter fun v => ¬ p v) := by
        intro v hv
        rw [mem_filter] at hv
        have hv' : v ∈ verts M := hM.verts_eq ▸ hv.1
        obtain ⟨e, he, hve⟩ := mem_verts.mp hv'
        exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨by rcases hve with rfl | rfl <;> simp, hv.2⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      rw [card_eq_sum_ones M]
      refine sum_le_sum fun e he => ?_
      have hpe := hex e he
      by_cases h1 : p e.1
      · have : ({e.1, e.2} : Finset (Fin n)).filter (fun v => ¬ p v) ⊆ {e.2} := by
          intro v hv
          simp only [mem_filter, mem_insert, mem_singleton] at hv
          rcases hv with ⟨rfl | rfl, hv⟩
          · exact absurd h1 hv
          · simp
        exact (card_le_card this).trans (by simp)
      · have h2 := hpe h1
        have : ({e.1, e.2} : Finset (Fin n)).filter (fun v => ¬ p v) ⊆ {e.1} := by
          intro v hv
          simp only [mem_filter, mem_insert, mem_singleton] at hv
          rcases hv with ⟨rfl | rfl, hv⟩
          · simp
          · exact absurd h2 hv
        exact (card_le_card this).trans (by simp)
    omega

/-- `altMat` is additive. -/
theorem altMat_add {R : Type*} [CommRing R] (x y : Edge n → R) :
    altMat (x + y) = altMat x + altMat y := by
  ext a b
  simp only [altMat, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

/-- `altMat` commutes with scalar multiplication. -/
theorem altMat_smul {R : Type*} [CommRing R] (s : R) (x : Edge n → R) :
    altMat (s • x) = s • altMat x := by
  ext a b
  simp only [altMat, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `altMat` commutes with ring homomorphisms. -/
theorem altMat_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (x : Edge n → R) :
    (altMat x).map f = altMat (fun e => f (x e)) := by
  ext a b
  simp only [altMat, Matrix.map_apply]
  split_ifs <;> simp

end General

/-! ### The grouping lemma -/

section Split

variable {K : Type*} [Field K] {σ : Type*} {n : ℕ}

/-- The vertices `< k`. -/
def lowSet (n k : ℕ) : Finset (Fin n) := univ.filter fun v => v.val < k

lemma mem_lowSet {k : ℕ} {v : Fin n} : v ∈ lowSet n k ↔ v.val < k := by simp [lowSet]

/-- The number of index sets in the grouping: even `I ⊆ [M]` with at most as many vertices
`≥ d` as vertices `< d`. -/
def pfCnt (n M d : ℕ) : ℕ :=
  ((lowSet n M).powerset.filter fun I =>
    Even I.card ∧ (I.filter fun v => ¬ v.val < d).card ≤ (I.filter fun v => v.val < d).card).card

/-- **Grouping lemma.**  Let `P, Q` be the upper entries of two alternating matrices, `P` with
entries in the variables `S₀` and vanishing on edges not meeting `[d]`, `Q` with entries in the
other variables, vanishing between `[M]` and the tail, and with entries on tail edges also in
`supported S₀` (constants, in practice).  Then `pfaff (altMat (P + Q))` is a sum of `pfCnt n M d`
separated products. -/
theorem sep_split (S₀ : Set σ) {d M : ℕ} (hdM : d ≤ M) (hM : Even (lowSet n M).card)
    (p q : Edge n → MvPolynomial σ K) (hp : ∀ e, p e ∈ supported K S₀)
    (hq : ∀ e, q e ∈ supported K S₀ᶜ) (hpD : ∀ e : Edge n, d ≤ e.1.1.val → p e = 0)
    (hqM : ∀ e : Edge n, e.1.1.val < M → M ≤ e.1.2.val → q e = 0)
    (hqt : ∀ e : Edge n, M ≤ e.1.1.val → q e ∈ supported K S₀) :
    Sep S₀ (pfaff (altMat (p + q)) univ) (pfCnt n M d) := by
  classical
  set Ms := lowSet n M with hMs
  set P := altMat p
  set Q := altMat q
  -- entries of `P` and `Q`
  have hPent : ∀ a b, P a b ∈ supported K S₀ := by
    intro a b; simp only [P, altMat]
    split_ifs
    · exact hp _
    · exact Subalgebra.neg_mem _ (hp _)
    · exact Subalgebra.zero_mem _
  have hQent : ∀ a b, Q a b ∈ supported K S₀ᶜ := by
    intro a b; simp only [Q, altMat]
    split_ifs
    · exact hq _
    · exact Subalgebra.neg_mem _ (hq _)
    · exact Subalgebra.zero_mem _
  have hQtail : ∀ a b, M ≤ a.val → M ≤ b.val → Q a b ∈ supported K S₀ := by
    intro a b ha hb; simp only [Q, altMat]
    split_ifs
    · exact hqt _ ha
    · exact Subalgebra.neg_mem _ (hqt _ hb)
    · exact Subalgebra.zero_mem _
  have hPout : ∀ a b, a < b → ¬ a.val < d → ¬ b.val < d → P a b = 0 := by
    intro a b hab ha _
    simp only [P, altMat, hab, ↓reduceDIte]
    exact hpD _ (not_lt.mp ha)
  have hQcross : ∀ a b, a < b → a.val < M → M ≤ b.val → Q a b = 0 := by
    intro a b hab ha hb
    simp only [Q, altMat, hab, ↓reduceDIte]
    exact hqM _ ha hb
  -- the sum formula
  have hsum : pfaff (altMat (p + q)) univ = pfaff (P + Q) univ := by
    rw [altMat_add]
  rw [hsum, pfaff_add]
  -- the block factorization of each `Q`-factor
  set G : Finset (Fin n) → MvPolynomial σ K := fun I₀ => pfaff Q (Ms \ I₀) with hG
  set H : Finset (Fin n) → MvPolynomial σ K := fun I =>
    (-1) ^ inv I (univ \ I) * pfaff P I *
      ((-1) ^ inv (Ms \ I) ((univ \ I) \ (Ms \ I)) * pfaff Q ((univ \ I) \ (Ms \ I))) with hH
  have hterm : ∀ I ∈ (univ : Finset (Fin n)).powerset,
      (-1 : MvPolynomial σ K) ^ inv I (univ \ I) * pfaff P I * pfaff Q (univ \ I) =
        H I * G (I ∩ Ms) := by
    intro I _
    have hsub : Ms \ I ⊆ univ \ I := sdiff_subset_sdiff (subset_univ _) le_rfl
    rw [pfaff_block Q hsub]
    · simp only [hH, hG]
      rw [show Ms \ (I ∩ Ms) = Ms \ I by ext v; simp [mem_sdiff]]
      ring
    · intro a ha b hb hab hiff
      have haI : a ∉ I := (mem_sdiff.mp ha).2
      have hbI : b ∉ I := (mem_sdiff.mp hb).2
      simp only [mem_sdiff, hMs, mem_lowSet, haI, hbI, not_false_eq_true, and_true] at hiff
      by_cases hA : a.val < M
      · have hB : ¬ b.val < M := hiff.mp hA
        exact hQcross a b hab hA (not_lt.mp hB)
      · exfalso
        have hB : b.val < M := by by_contra hB; exact hA (hiff.mpr hB)
        exact hA (lt_trans (Fin.lt_def.mp hab) hB)
  rw [sum_congr rfl hterm]
  -- group by `I ∩ [M]`
  have hmaps : ∀ I ∈ (univ : Finset (Fin n)).powerset, I ∩ Ms ∈ Ms.powerset :=
    fun I _ => mem_powerset.mpr inter_subset_right
  rw [← sum_fiberwise_of_maps_to hmaps]
  set F : Finset (Fin n) → MvPolynomial σ K := fun I₀ =>
    ∑ I ∈ (univ : Finset (Fin n)).powerset with I ∩ Ms = I₀, H I with hF
  have hfib : ∀ I₀ ∈ Ms.powerset,
      ∑ I ∈ (univ : Finset (Fin n)).powerset with I ∩ Ms = I₀, H I * G (I ∩ Ms) = F I₀ * G I₀ := by
    intro I₀ _
    rw [hF, sum_mul]
    refine sum_congr rfl fun I hI => ?_
    rw [(mem_filter.mp hI).2]
  rw [sum_congr rfl hfib]
  -- restrict to the admissible `I₀`
  set adm : Finset (Fin n) → Prop := fun I =>
    Even I.card ∧ (I.filter fun v => ¬ v.val < d).card ≤ (I.filter fun v => v.val < d).card
  have hrestrict : ∑ I₀ ∈ Ms.powerset, F I₀ * G I₀ =
      ∑ I₀ ∈ Ms.powerset.filter adm, F I₀ * G I₀ := by
    rw [sum_filter]
    refine sum_congr rfl fun I₀ hI₀ => ?_
    split_ifs with hadm
    · rfl
    · have hI₀M : I₀ ⊆ Ms := mem_powerset.mp hI₀
      simp only [not_and_or] at hadm
      rcases hadm with hodd | hbig
      · -- odd `I₀`: the complementary `Q`-factor vanishes
        have : Odd (Ms \ I₀).card := by
          rw [card_sdiff_of_subset hI₀M]
          rw [Nat.not_even_iff_odd] at hodd
          obtain ⟨k, hk⟩ := hM
          obtain ⟨l, hl⟩ := hodd
          have hle := card_le_card hI₀M
          exact ⟨k - l - 1, by omega⟩
        simp only [hG]
        rw [pfaff_eq_zero_of_odd Q this, mul_zero]
      · -- too many vertices outside `[d]`: every `P`-factor vanishes
        have hF0 : F I₀ = 0 := by
          simp only [hF]
          refine sum_eq_zero fun I hI => ?_
          have hIM : I ∩ Ms = I₀ := (mem_filter.mp hI).2
          have hlow : I.filter (fun v => v.val < d) = I₀.filter (fun v => v.val < d) := by
            ext v
            simp only [mem_filter, ← hIM, mem_inter, hMs, mem_lowSet]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_lt_of_le h2 hdM⟩, h2⟩
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          have hhigh : I₀.filter (fun v => ¬ v.val < d) ⊆ I.filter (fun v => ¬ v.val < d) := by
            intro v hv
            simp only [mem_filter, ← hIM, mem_inter] at hv ⊢
            exact ⟨hv.1.1, hv.2⟩
          have hlt : (I.filter fun v => v.val < d).card < (I.filter fun v => ¬ v.val < d).card := by
            rw [hlow]
            exact lt_of_lt_of_le (not_le.mp hbig) (card_le_card hhigh)
          simp only [hH]
          rw [pfaff_eq_zero_of_many_out (fun v : Fin n => v.val < d) hPout hlt]
          ring
        rw [hF0, zero_mul]
  rw [hrestrict]
  refine sep_of_sum _ F G (fun I₀ _ => ?_) (fun I₀ _ => ?_)
  · -- `F I₀` lies in `supported S₀`
    simp only [hF]
    refine Subalgebra.sum_mem _ fun I _ => ?_
    simp only [hH]
    have hP : pfaff P I ∈ supported K S₀ := pfaff_mem _ fun a _ b _ _ => hPent a b
    have hQ : pfaff Q ((univ \ I) \ (Ms \ I)) ∈ supported K S₀ := by
      refine pfaff_mem _ fun a ha b hb _ => ?_
      have hta : M ≤ a.val := by
        simp only [mem_sdiff, mem_univ, true_and, hMs, mem_lowSet, not_and, not_not] at ha
        by_contra h; exact ha.1 (ha.2 (not_le.mp h))
      have htb : M ≤ b.val := by
        simp only [mem_sdiff, mem_univ, true_and, hMs, mem_lowSet, not_and, not_not] at hb
        by_contra h; exact hb.1 (hb.2 (not_le.mp h))
      exact hQtail a b hta htb
    have hs : ∀ k : ℕ, ((-1 : MvPolynomial σ K) ^ k) ∈ supported K S₀ := fun k =>
      Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hs _) hP) (Subalgebra.mul_mem _ (hs _) hQ)
  · exact pfaff_mem _ fun a _ b _ _ => hQent a b

end Split

/-! ### Unipotent congruences -/

section Unipotent

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Congruence by a unipotent matrix** `1 + ∑_{p ∈ F} c_p E_{p.1 p.2}` whose targets `p.1`
are never sources `q.2`: it is a product of transvections, so it preserves alternation and the
Pfaffian (`pfaff_transvection`). -/
theorem pfaff_unipotent {Y : Matrix (Fin n) (Fin n) R} (hY : IsAlt Y)
    (F : Finset (Fin n × Fin n)) (c : Fin n × Fin n → R) (hF : ∀ p ∈ F, ∀ q ∈ F, p.2 ≠ q.1) :
    IsAlt ((1 + ∑ p ∈ F, Matrix.single p.1 p.2 (c p)) * Y *
        (1 + ∑ p ∈ F, Matrix.single p.1 p.2 (c p))ᵀ) ∧
      pfaff ((1 + ∑ p ∈ F, Matrix.single p.1 p.2 (c p)) * Y *
        (1 + ∑ p ∈ F, Matrix.single p.1 p.2 (c p))ᵀ) univ = pfaff Y univ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hY]
  | insert a F ha ih =>
    have hF' : ∀ p ∈ F, ∀ q ∈ F, p.2 ≠ q.1 := fun p hp q hq =>
      hF p (mem_insert_of_mem hp) q (mem_insert_of_mem hq)
    obtain ⟨ih1, ih2⟩ := ih hF'
    set T := 1 + ∑ p ∈ F, Matrix.single p.1 p.2 (c p) with hT
    have hprod : 1 + ∑ p ∈ insert a F, Matrix.single p.1 p.2 (c p) =
        (1 + Matrix.single a.1 a.2 (c a)) * T := by
      rw [sum_insert ha, hT, add_mul, one_mul, mul_add, mul_one, mul_sum]
      have : ∑ q ∈ F, Matrix.single a.1 a.2 (c a) * Matrix.single q.1 q.2 (c q) = 0 :=
        sum_eq_zero fun q hq =>
          Matrix.single_mul_single_of_ne (h := hF a (mem_insert_self _ _) q
            (mem_insert_of_mem hq)) ..
      rw [this, add_zero]
      abel
    have hconj : (1 + ∑ p ∈ insert a F, Matrix.single p.1 p.2 (c p)) * Y *
        (1 + ∑ p ∈ insert a F, Matrix.single p.1 p.2 (c p))ᵀ =
        (1 + Matrix.single a.1 a.2 (c a)) * (T * Y * Tᵀ) *
          (1 + Matrix.single a.1 a.2 (c a))ᵀ := by
      rw [hprod, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hne : a.2 ≠ a.1 := fun h =>
      hF a (mem_insert_self _ _) a (mem_insert_self _ _) h
    rw [hconj]
    exact ⟨isAlt_transvection ih1 a.2 a.1 (c a),
      (pfaff_transvection ih1 hne (c a) (fun _ => mem_univ _)).trans ih2⟩

/-- Entries of a congruence by `1 + E`. -/
theorem congr_apply (E Y : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    ((1 + E) * Y * (1 + E)ᵀ : Matrix (Fin n) (Fin n) R) a b = Y a b + ∑ i, E a i * Y i b +
      ∑ k, Y a k * E b k + ∑ k, (∑ i, E a i * Y i k) * E b k := by
  have : (1 + E) * Y * (1 + E)ᵀ = Y + E * Y + Y * Eᵀ + E * Y * Eᵀ := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, one_mul, mul_one]
    abel
  rw [this]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- A vanishing criterion for an entry of a congruence by `1 + E`. -/
theorem congr_apply_eq_zero (E Y : Matrix (Fin n) (Fin n) R) (a b : Fin n) (h0 : Y a b = 0)
    (h1 : ∀ i, E a i = 0 ∨ Y i b = 0) (h2 : ∀ k, E b k = 0 ∨ Y a k = 0)
    (h3 : ∀ i k, E a i = 0 ∨ Y i k = 0 ∨ E b k = 0) :
    ((1 + E) * Y * (1 + E)ᵀ : Matrix (Fin n) (Fin n) R) a b = 0 := by
  rw [congr_apply, h0]
  have s1 : ∑ i, E a i * Y i b = 0 := sum_eq_zero fun i _ => by
    rcases h1 i with h | h <;> simp [h]
  have s2 : ∑ k, Y a k * E b k = 0 := sum_eq_zero fun k _ => by
    rcases h2 k with h | h <;> simp [h]
  have s3 : ∑ k, (∑ i, E a i * Y i k) * E b k = 0 := sum_eq_zero fun k _ => by
    rw [sum_mul]
    exact sum_eq_zero fun i _ => by
      rcases h3 i k with h | h | h <;> simp [h]
  rw [s1, s2, s3]; ring

/-- Matrices with all entries in a subalgebra. -/
def EntriesIn {K : Type*} [CommRing K] [Algebra K R] (Sub : Subalgebra K R)
    (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j, A i j ∈ Sub

theorem EntriesIn.mul {K : Type*} [CommRing K] [Algebra K R] {Sub : Subalgebra K R}
    {A B : Matrix (Fin n) (Fin n) R} (hA : EntriesIn Sub A) (hB : EntriesIn Sub B) :
    EntriesIn Sub (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hA i k) (hB k j)

theorem EntriesIn.transpose {K : Type*} [CommRing K] [Algebra K R] {Sub : Subalgebra K R}
    {A : Matrix (Fin n) (Fin n) R} (hA : EntriesIn Sub A) : EntriesIn Sub Aᵀ :=
  fun i j => hA j i

end Unipotent

/-! ### The generic case of the upper bound -/

section Generic

variable {K : Type*} [Field K] {n : ℕ}

/-- The edges meeting `[0, d)`: `S_d` is `coordSpace (starE n d)`. -/
def starE (n d : ℕ) : Finset (Edge n) := univ.filter fun e => e.1.1.val < d

/-- The edges inside `[0, M)`: `K_M` is `coordSpace (cliqueE n M)`. -/
def cliqueE (n M : ℕ) : Finset (Edge n) := univ.filter fun e => e.1.2.val < M

lemma card_lowSet {M : ℕ} (hMn : M ≤ n) : (lowSet n M).card = M := by
  unfold lowSet
  rw [show (univ.filter fun v : Fin n => v.val < M) = univ.filter fun v : Fin n => v < M from rfl,
    Fin.card_filter_val_lt]
  exact min_eq_right hMn

lemma card_ctr_eq {c : ℕ} (hc : c ≤ n) : (ctr n c).card = c := card_lowSet hc

lemma altMat_eq_zero_of {R : Type*} [CommRing R] {x : Edge n → R} {a b : Fin n}
    (h : ∀ e : Edge n, ((e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = b ∧ e.1.2 = a)) → x e = 0) :
    altMat x a b = 0 := by
  unfold altMat
  split_ifs with h1 h2
  · exact h _ (Or.inl ⟨rfl, rfl⟩)
  · rw [h _ (Or.inr ⟨rfl, rfl⟩), neg_zero]
  · rfl

/-- **The upper bound for a generic shift.**  If some invertible `W` agrees with `altMat Z` on
the tail block (vertices `≥ M`) and vanishes between `[M]` and the tail, then for all families
`A` in `S_d` and `B` in `K_M` the restriction is a sum of `pfCnt n M d` separated products. -/
theorem sep_generic {d M : ℕ} (hdM : d ≤ M) (hM : Even M) (hMn : M ≤ n) (Z : Edge n → K)
    (W : Matrix (Fin n) (Fin n) K) (hW : IsUnit W.det)
    (hWt : ∀ u v : Fin n, M ≤ u.val → M ≤ v.val → W u v = altMat Z u v)
    (hWc : ∀ u v : Fin n, u.val < M → M ≤ v.val → W u v = 0) {m m' : ℕ}
    (A : Fin m → Edge n → K) (B : Fin m' → Edge n → K)
    (hA : ∀ i (e : Edge n), d ≤ e.1.1.val → A i e = 0)
    (hB : ∀ j (e : Edge n), M ≤ e.1.2.val → B j e = 0) :
    Sep (Set.range Sum.inl) (restr (pfPoly K n) Z A B) (pfCnt n M d) := by
  classical
  set S₀ : Set (Fin m ⊕ Fin m') := Set.range Sum.inl
  -- the three parts of the translated matrix
  set z : Edge n → MvPolynomial (Fin m ⊕ Fin m') K := fun e => C (Z e) with hz
  set α : Edge n → MvPolynomial (Fin m ⊕ Fin m') K :=
    fun e => ∑ i, C (A i e) * X (Sum.inl i) with hα
  set β : Edge n → MvPolynomial (Fin m ⊕ Fin m') K :=
    fun e => ∑ j, C (B j e) * X (Sum.inr j) with hβ
  have hrestr : restr (pfPoly K n) Z A B = pfaff (altMat (z + α + β)) univ := by
    rw [restr, aeval_pfPoly]
    rfl
  -- the elimination coefficients
  set Zm : Matrix (Fin n) (Fin n) K := altMat Z with hZm
  set zrow : Fin n → Fin n → K := fun u v => if M ≤ v.val then Zm u v else 0 with hzrow
  set cv : Fin n → Fin n → K := fun u => -(zrow u ᵥ* W⁻¹) with hcv
  set E0 : Fin n → Fin n → K := fun u i =>
    if d ≤ u.val ∧ u.val < M ∧ M ≤ i.val then cv u i else 0 with hE0
  have hkill : ∀ u v : Fin n, d ≤ u.val → u.val < M → M ≤ v.val →
      Zm u v + ∑ i, E0 u i * Zm i v = 0 := by
    intro u v hdu huM hv
    have h1 : ∑ i, E0 u i * Zm i v = ∑ i, cv u i * W i v := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : M ≤ i.val
      · simp only [hE0, hdu, huM, hi, and_self, ite_true]
        rw [hWt i v hi hv]
      · simp only [hE0, hi, and_false, ite_false, zero_mul]
        rw [hWc i v (not_le.mp hi) hv, mul_zero]
    have h2 : ∑ i, cv u i * W i v = (cv u ᵥ* W) v := rfl
    have h3 : cv u ᵥ* W = -zrow u := by
      rw [hcv, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul W hW,
        Matrix.vecMul_one]
    rw [h1, h2, h3]
    simp [hzrow, hv]
  -- the unipotent matrix
  set F : Finset (Fin n × Fin n) :=
    (univ ×ˢ univ).filter fun p => d ≤ p.1.val ∧ p.1.val < M ∧ M ≤ p.2.val with hF
  set cc : Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m') K := fun p => C (cv p.1 p.2)
  set E : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m ⊕ Fin m') K) :=
    ∑ p ∈ F, Matrix.single p.1 p.2 (cc p) with hEdef
  have hE : ∀ u i, E u i = C (E0 u i) := by
    intro u i
    rw [hEdef, Matrix.sum_apply]
    simp only [Matrix.single_apply]
    by_cases hc : d ≤ u.val ∧ u.val < M ∧ M ≤ i.val
    · rw [sum_eq_single (u, i)]
      · simp [cc, hE0, hc]
      · rintro ⟨a, b⟩ _ hne
        simp only [ite_eq_right_iff, and_imp]
        rintro rfl rfl; exact absurd rfl hne
      · intro h; exact absurd (by simp [hF, hc]) h
    · rw [sum_eq_zero]
      · simp [hE0, hc]
      · rintro ⟨a, b⟩ hp
        simp only [hF, mem_filter] at hp
        simp only [ite_eq_right_iff, and_imp]
        rintro rfl rfl; exact absurd hp.2 hc
  have hEz : ∀ u i, (¬ (d ≤ u.val ∧ u.val < M ∧ M ≤ i.val)) → E u i = 0 := by
    intro u i h; rw [hE]; simp [hE0, h]
  have hErow : ∀ u i, M ≤ u.val → E u i = 0 := fun u i hu => hEz u i (by omega)
  set T := 1 + E with hT
  have hTF : T = 1 + ∑ p ∈ F, Matrix.single p.1 p.2 (cc p) := rfl
  -- the congruence preserves the Pfaffian
  have hpf : pfaff (altMat (z + α + β)) univ = pfaff (T * altMat (z + α + β) * Tᵀ) univ := by
    rw [hTF]
    refine ((pfaff_unipotent (isAlt_altMat _) F cc ?_).2).symm
    intro p hp q hq
    simp only [hF, mem_filter] at hp hq
    intro h; have := congrArg Fin.val h; omega
  -- split the congruence
  set Yz := altMat z
  set Ya := altMat α
  set Yb := altMat β
  have hsplitM : T * altMat (z + α + β) * Tᵀ = T * Yz * Tᵀ + T * Ya * Tᵀ + T * Yb * Tᵀ := by
    rw [altMat_add, altMat_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  -- membership facts
  have hconst : ∀ (Sub : Subalgebra K (MvPolynomial (Fin m ⊕ Fin m') K)) (k : K), C k ∈ Sub :=
    fun Sub k => by rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
  have hTin : ∀ Sub : Subalgebra K (MvPolynomial (Fin m ⊕ Fin m') K), EntriesIn Sub T := by
    intro Sub i j
    rw [hT, Matrix.add_apply, hE, Matrix.one_apply]
    split_ifs
    · exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (hconst _ _)
    · exact Subalgebra.add_mem _ (Subalgebra.zero_mem _) (hconst _ _)
  have haltin : ∀ (Sub : Subalgebra K (MvPolynomial (Fin m ⊕ Fin m') K))
      (x : Edge n → MvPolynomial (Fin m ⊕ Fin m') K), (∀ e, x e ∈ Sub) →
      EntriesIn Sub (altMat x) := by
    intro Sub x hx a b
    unfold altMat
    split_ifs
    · exact hx _
    · exact Subalgebra.neg_mem _ (hx _)
    · exact Subalgebra.zero_mem _
  have hzin : ∀ Sub : Subalgebra K (MvPolynomial (Fin m ⊕ Fin m') K),
      EntriesIn Sub (T * Yz * Tᵀ) := fun Sub =>
    ((hTin Sub).mul (haltin Sub z fun e => hconst _ _)).mul (hTin Sub).transpose
  have hain : EntriesIn (supported K S₀) (T * Ya * Tᵀ) :=
    ((hTin _).mul (haltin _ α fun e => Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (hconst _ _) (X_inl_mem i))).mul (hTin _).transpose
  have hbin : EntriesIn (supported K S₀ᶜ) (T * Yb * Tᵀ) :=
    ((hTin _).mul (haltin _ β fun e => Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.mul_mem _ (hconst _ _) (X_inr_mem j))).mul (hTin _).transpose
  -- vanishing of the parts
  have hYa0 : ∀ a b : Fin n, d ≤ a.val → d ≤ b.val → Ya a b = 0 := by
    intro a b ha hb
    refine altMat_eq_zero_of fun e he => ?_
    have : d ≤ e.1.1.val := by rcases he with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
    simp [hα, hA _ e this]
  have hYb0 : ∀ a b : Fin n, (M ≤ a.val ∨ M ≤ b.val) → Yb a b = 0 := by
    intro a b hab
    refine altMat_eq_zero_of fun e he => ?_
    have : M ≤ e.1.2.val := by
      have hlt := Fin.lt_def.mp e.2
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hlt <;> rw [h2] at hlt ⊢ <;> omega
    simp [hβ, hB _ e this]
  have hEd : ∀ u i, E u i = 0 ∨ M ≤ i.val := by
    intro u i
    by_cases h : d ≤ u.val ∧ u.val < M ∧ M ≤ i.val
    · exact Or.inr h.2.2
    · exact Or.inl (hEz u i h)
  have hTa0 : ∀ a b : Fin n, d ≤ a.val → d ≤ b.val → (T * Ya * Tᵀ) a b = 0 := by
    intro a b ha hb
    refine congr_apply_eq_zero E Ya a b (hYa0 a b ha hb) (fun i => ?_) (fun k => ?_)
      (fun i k => ?_)
    · rcases hEd a i with h | h
      · exact Or.inl h
      · exact Or.inr (hYa0 i b (by omega) hb)
    · rcases hEd b k with h | h
      · exact Or.inl h
      · exact Or.inr (hYa0 a k ha (by omega))
    · rcases hEd a i with h | h
      · exact Or.inl h
      · rcases hEd b k with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl (hYa0 i k (by omega) (by omega)))
  have hTb0 : ∀ a b : Fin n, M ≤ b.val → (T * Yb * Tᵀ) a b = 0 := by
    intro a b hb
    exact congr_apply_eq_zero E Yb a b (hYb0 a b (Or.inr hb))
      (fun i => Or.inr (hYb0 i b (Or.inr hb))) (fun k => Or.inl (hErow b k hb))
      (fun i k => Or.inr (Or.inr (hErow b k hb)))
  have hTz0 : ∀ a b : Fin n, d ≤ a.val → a.val < M → M ≤ b.val → (T * Yz * Tᵀ) a b = 0 := by
    intro a b hda haM hb
    rw [hT, congr_apply]
    have s2 : ∑ k, Yz a k * E b k = 0 := sum_eq_zero fun k _ => by rw [hErow b k hb, mul_zero]
    have s3 : ∑ k, (∑ i, E a i * Yz i k) * E b k = 0 :=
      sum_eq_zero fun k _ => by rw [hErow b k hb, mul_zero]
    have hYz : ∀ x y, Yz x y = C (Zm x y) := by
      intro x y
      simp only [Yz, hZm, hz, altMat]
      split_ifs <;> simp
    rw [s2, s3, add_zero, add_zero, hYz]
    simp only [hE, hYz, ← C_mul, ← map_sum, ← C_add]
    rw [hkill a b hda haM hb, C_0]
  -- the decomposition `P + Q`
  set pp : Edge n → MvPolynomial (Fin m ⊕ Fin m') K := fun e =>
    (T * Ya * Tᵀ) e.1.1 e.1.2 + (if e.1.1.val < d then (T * Yz * Tᵀ) e.1.1 e.1.2 else 0) with hpp
  set qq : Edge n → MvPolynomial (Fin m ⊕ Fin m') K := fun e =>
    (T * Yb * Tᵀ) e.1.1 e.1.2 + (if e.1.1.val < d then 0 else (T * Yz * Tᵀ) e.1.1 e.1.2) with hqq
  have hfinal : pfaff (T * altMat (z + α + β) * Tᵀ) univ = pfaff (altMat (pp + qq)) univ := by
    refine pfaff_congr fun a _ b _ hab => ?_
    rw [hsplitM]
    simp only [altMat, hab, ↓reduceDIte, Pi.add_apply, hpp, hqq, Matrix.add_apply]
    split_ifs <;> ring
  rw [hrestr, hpf, hfinal]
  refine sep_split S₀ hdM (by rw [card_lowSet hMn]; exact hM) pp qq (fun e => ?_) (fun e => ?_)
    (fun e he => ?_) (fun e he1 he2 => ?_) (fun e he => ?_)
  · simp only [hpp]
    refine Subalgebra.add_mem _ (hain _ _) ?_
    split_ifs
    · exact hzin _ _ _
    · exact Subalgebra.zero_mem _
  · simp only [hqq]
    refine Subalgebra.add_mem _ (hbin _ _) ?_
    split_ifs
    · exact Subalgebra.zero_mem _
    · exact hzin _ _ _
  · have hlt := Fin.lt_def.mp e.2
    simp only [hpp, show ¬ e.1.1.val < d by omega, ite_false, add_zero]
    exact hTa0 _ _ he (by omega)
  · simp only [hqq]
    rw [hTb0 _ _ he2, zero_add]
    split_ifs with h
    · rfl
    · exact hTz0 _ _ (not_lt.mp h) he1 he2
  · have hlt := Fin.lt_def.mp e.2
    simp only [hqq, show ¬ e.1.1.val < d by omega, ite_false]
    rw [hTb0 _ _ (by omega), zero_add]
    exact hzin _ _ _

end Generic

/-! ### From generic shifts to all shifts -/

section Limit

variable {K : Type*} [Field K] {σ : Type*}

/-- **Degeneration with an exceptional set.**  If the specialization of `g` at `s` is a sum of
at most `w` separated products for every `s` that is not a root of a nonzero polynomial `q`, then
so is the specialization at `s = 0`. -/
theorem sep_map_eval_zero' [Infinite K] {S : Set σ} {g : MvPolynomial σ (Polynomial K)} {w : ℕ}
    {q : Polynomial K} (hq : q ≠ 0)
    (h : ∀ s : K, q.eval s ≠ 0 → Sep S (MvPolynomial.map (Polynomial.evalRingHom s) g) w) :
    Sep S (MvPolynomial.map (Polynomial.evalRingHom 0) g) w := by
  classical
  by_contra hne
  obtain ⟨μ, ν, hμ, hν, hdet⟩ := exists_testMinor_of_not_sep hne
  set D : Polynomial K := (Matrix.of fun i j => g.coeff (μ i + ν j)).det with hDdef
  have hev : ∀ s, D.eval s = (Matrix.of fun i j =>
      (MvPolynomial.map (Polynomial.evalRingHom s) g).coeff (μ i + ν j)).det := by
    intro s
    rw [← Polynomial.coe_evalRingHom, hDdef, RingHom.map_det]
    congr 1
  have hD : D ≠ 0 := by
    intro h0
    apply hdet
    rw [← hev, h0, Polynomial.eval_zero]
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (D.roots.toFinset ∪ q.roots.toFinset)
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, Multiset.mem_toFinset,
    Polynomial.mem_roots hD, Polynomial.mem_roots hq, Polynomial.IsRoot.def,
    Polynomial.IsRoot.def] at hs
  have := (h s hs.2).card_le_of_testMinor μ ν hμ hν (by rw [← hev]; exact hs.1)
  simp at this

variable {n : ℕ}

/-- The unit pairs `{2k, 2k+1}` as an edge vector. -/
def Jall (n : ℕ) : Edge n → K := fun e => if e.1.1.val % 2 = 0 ∧ e.1.2.val = e.1.1.val + 1 then 1 else 0

lemma Jn_apply (hn : Even n) (u v : Fin n) :
    altMat (Jall n : Edge n → K) u v = if v = mate u then (if u.val % 2 = 0 then 1 else -1) else 0 := by
  have hm := mate_val hn u
  have hv : v = mate u ↔ v.val = if u.val % 2 = 0 then u.val + 1 else u.val - 1 := by
    rw [Fin.ext_iff, hm]
  unfold altMat Jall
  by_cases h1 : u < v
  · rw [dite_eq_left h1]
    have h1' := Fin.lt_def.mp h1
    by_cases hc : u.val % 2 = 0 ∧ v.val = u.val + 1
    · rw [ite_eq_left hc, ite_eq_left (hv.mpr (by rw [ite_eq_left hc.1]; exact hc.2)), ite_eq_left hc.1]
    · rw [ite_eq_right hc]
      by_cases hvm : v = mate u
      · exfalso; rw [hv] at hvm; split_ifs at hvm with hu <;> omega
      · rw [ite_eq_right hvm]
  · rw [dite_eq_right h1]
    by_cases h2 : v < u
    · rw [dite_eq_left h2]
      have h2' := Fin.lt_def.mp h2
      by_cases hc : v.val % 2 = 0 ∧ u.val = v.val + 1
      · rw [ite_eq_left hc]
        have hu : ¬ u.val % 2 = 0 := by omega
        rw [ite_eq_left (hv.mpr (by rw [ite_eq_right hu]; omega)), ite_eq_right hu]
      · rw [ite_eq_right hc, neg_zero]
        by_cases hvm : v = mate u
        · exfalso; rw [hv] at hvm; split_ifs at hvm with hu <;> omega
        · rw [ite_eq_right hvm]
    · rw [dite_eq_right h2]
      have : u = v := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst this
      rw [ite_eq_right (mate_ne hn u).symm]

lemma Jn_mul_self (hn : Even n) :
    altMat (Jall n : Edge n → K) * altMat (Jall n) = -1 := by
  ext u w
  rw [Matrix.mul_apply, Finset.sum_eq_single (mate u)]
  · rw [Jn_apply hn, Jn_apply hn, ite_eq_left rfl, mate_mate hn]
    have hm := mate_val hn u
    by_cases hw : w = u
    · subst hw
      rw [ite_eq_left rfl]
      simp only [Matrix.neg_apply, Matrix.one_apply_eq]
      split_ifs at hm with h0 <;> split_ifs with h1 <;> first | (exfalso; omega) | norm_num
    · rw [ite_eq_right hw, mul_zero]
      simp [Matrix.neg_apply, Matrix.one_apply_ne (Ne.symm hw)]
  · intro v _ hv
    rw [Jn_apply hn, ite_eq_right hv, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma det_Jn_ne_zero (hn : Even n) : (altMat (Jall n : Edge n → K)).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (Jn_mul_self (K := K) hn)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_neg, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) this.symm

lemma Jn_cross (hn : Even n) {M : ℕ} (hM : Even M) {u v : Fin n} (hu : u.val < M)
    (hv : M ≤ v.val) : altMat (Jall n : Edge n → K) u v = 0 := by
  rw [Jn_apply hn, ite_eq_right]
  intro h
  have := congrArg Fin.val h
  rw [mate_val hn] at this
  obtain ⟨k, hk⟩ := hM
  split_ifs at this <;> omega

/-- The tail block of `altMat Z`, zero elsewhere. -/
def tailBlock (M : ℕ) (Z : Edge n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u v => if M ≤ u.val ∧ M ≤ v.val then altMat Z u v else 0

lemma det_tailBlock_add (hn : Even n) (M : ℕ) (Z : Edge n → K) (s : K) :
    (tailBlock M Z + s • altMat (Jall n)).det =
      (altMat (Jall n : Edge n → K)).det * ((altMat (Jall n) * tailBlock M Z).charpoly.eval s) := by
  rw [Matrix.eval_charpoly, ← Matrix.det_mul]
  congr 1
  have hsc : (Matrix.scalar (Fin n) s : Matrix (Fin n) (Fin n) K) = s • (1 : Matrix _ _ K) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hsc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, Jn_mul_self hn]
  simp only [Matrix.neg_mul, Matrix.one_mul, sub_neg_eq_add]
  abel

/-- The shifted family as a polynomial in the parameter `s`. -/
lemma map_eval_restrJ (s : K) (Z J : Edge n → K) {m m' : ℕ} (A : Fin m → Edge n → K)
    (B : Fin m' → Edge n → K) :
    MvPolynomial.map (Polynomial.evalRingHom s)
      (aeval (fun x => C (Polynomial.C (Z x) + Polynomial.C (J x) * Polynomial.X) +
        ∑ i, C (Polynomial.C (A i x)) * X (Sum.inl i) +
        ∑ j, C (Polynomial.C (B j x)) * X (Sum.inr j)) (MvPolynomial.map Polynomial.C
          (pfPoly K n))) =
      restr (pfPoly K n) (Z + s • J) A B := by
  rw [restr, map_aeval, coe_eval₂Hom, eval₂_map, aeval_def]
  congr 1
  · ext a
    simp
  · funext x
    simp [map_add, map_sum, map_mul]
    ring

end Limit

/-! ### Equation `(pfexact)`: the upper bound -/

section Upper

variable {K : Type*} [Field K] {n : ℕ}

/-- **Equation `(pfexact)`, upper bound.**  Over an infinite field, for even `n, M` and
`d ≤ M ≤ n`, `R(S_d, K_M) ≤ pfCnt n M d` (`= pfExact M d`, see `pfCnt_eq`). -/
theorem pfexact_upper_cnt [Infinite K] {M d : ℕ} (hn : Even n) (hM : Even M) (hdM : d ≤ M)
    (hMn : M ≤ n) :
    CutLE (pfPoly K n) (coordSpace (starE n d)) (coordSpace (cliqueE n M)) (pfCnt n M d) := by
  classical
  intro Z m m' A B hA hB
  have hA' : ∀ i (e : Edge n), d ≤ e.1.1.val → A i e = 0 := fun i e he =>
    mem_coordSpace.mp (hA i) e (by simp [starE]; omega)
  have hB' : ∀ j (e : Edge n), M ≤ e.1.2.val → B j e = 0 := fun j e he =>
    mem_coordSpace.mp (hB j) e (by simp [cliqueE]; omega)
  set J : Edge n → K := Jall n
  set q := (altMat J * tailBlock M Z).charpoly with hqdef
  have hq : q ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have key := sep_map_eval_zero' (S := Set.range Sum.inl) (w := pfCnt n M d) hq
    (g := aeval (fun x => C (Polynomial.C (Z x) + Polynomial.C (J x) * Polynomial.X) +
        ∑ i, C (Polynomial.C (A i x)) * X (Sum.inl i) +
        ∑ j, C (Polynomial.C (B j x)) * X (Sum.inr j)) (MvPolynomial.map Polynomial.C
          (pfPoly K n))) (fun s hs => by
      rw [map_eval_restrJ]
      refine sep_generic hdM hM hMn (Z + s • J) (tailBlock M Z + s • altMat J) ?_ ?_ ?_ A B
        hA' hB'
      · rw [det_tailBlock_add hn, isUnit_iff_ne_zero]
        exact mul_ne_zero (det_Jn_ne_zero hn) hs
      · intro u v hu hv
        rw [altMat_add, altMat_smul]
        simp [tailBlock, hu, hv]
      · intro u v hu hv
        have hJ : altMat J u v = 0 := Jn_cross hn hM hu hv
        simp only [Matrix.add_apply, Matrix.smul_apply, tailBlock, Matrix.of_apply,
          show ¬ (M ≤ u.val ∧ M ≤ v.val) by omega, ite_false, hJ, smul_zero, add_zero])
  rw [map_eval_restrJ, zero_smul, add_zero] at key
  exact key

end Upper

/-! ### The count -/

section Count

variable {n : ℕ}

/-- The right side of `(pfexact)`: `∑_{t ≤ d, t ≡ d (mod 2)} binom(M, t)`. -/
def pfExact (M d : ℕ) : ℕ := ∑ t ∈ range (d + 1), if t % 2 = d % 2 then M.choose t else 0

/-- Toggling `[d]` maps the index sets of the grouping bijectively onto the subsets of `[M]` of
size `≤ d` and parity `d`: `pfCnt n M d = pfExact M d`. -/
theorem pfCnt_eq {M d : ℕ} (hdM : d ≤ M) (hMn : M ≤ n) : pfCnt n M d = pfExact M d := by
  classical
  set Ms := lowSet n M
  set Ds := lowSet n d
  have hDM : Ds ⊆ Ms := fun v hv => by
    rw [mem_lowSet] at hv ⊢; omega
  have hDcard : Ds.card = d := card_lowSet (by omega)
  set τ : Finset (Fin n) → Finset (Fin n) := fun I => (I \ Ds) ∪ (Ds \ I) with hτ
  have hττ : ∀ I, τ (τ I) = I := by
    intro I; ext v; simp only [hτ, mem_union, mem_sdiff]; tauto
  have hτsub : ∀ I ⊆ Ms, τ I ⊆ Ms := by
    intro I hI v hv
    simp only [hτ, mem_union, mem_sdiff] at hv
    rcases hv with ⟨h, -⟩ | ⟨h, -⟩
    · exact hI h
    · exact hDM h
  -- the key equivalence
  have hkey : ∀ I : Finset (Fin n),
      (Even I.card ∧ (I.filter fun v => ¬ v.val < d).card ≤ (I.filter fun v => v.val < d).card) ↔
        ((τ I).card ≤ d ∧ (τ I).card % 2 = d % 2) := by
    intro I
    have e1 : I \ Ds = I.filter fun v => ¬ v.val < d := by
      ext v; simp [Ds, mem_lowSet]
    have e2 : Ds ∩ I = I.filter fun v => v.val < d := by
      ext v; simp [Ds, mem_lowSet, and_comm]
    have hdisj : Disjoint (I \ Ds) (Ds \ I) := disjoint_sdiff_sdiff
    have hc : (τ I).card = (I.filter fun v => ¬ v.val < d).card + (Ds \ I).card := by
      rw [hτ, card_union_of_disjoint hdisj, e1]
    have h2 := card_sdiff_add_card_inter Ds I
    rw [e2, hDcard] at h2
    have h3 := card_filter_add_card_filter_not (s := I) (fun v : Fin n => v.val < d)
    rw [hc, Nat.even_iff]
    omega
  have h1 : pfCnt n M d =
      (Ms.powerset.filter fun J => J.card ≤ d ∧ J.card % 2 = d % 2).card := by
    unfold pfCnt
    refine card_nbij' τ τ ?_ ?_ (fun I _ => hττ I) (fun J _ => hττ J)
    · intro I hI
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hI ⊢
      exact ⟨hτsub I hI.1, (hkey I).mp hI.2⟩
    · intro J hJ
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hJ ⊢
      refine ⟨hτsub J hJ.1, (hkey (τ J)).mpr ?_⟩
      rw [hττ]; exact hJ.2
  rw [h1, card_eq_sum_card_fiberwise (f := card) (t := range (d + 1))]
  · unfold pfExact
    refine sum_congr rfl fun t htr => ?_
    rw [mem_range] at htr
    split_ifs with ht
    · rw [← card_lowSet (n := n) hMn, ← card_powersetCard]
      congr 1
      ext J
      simp only [mem_filter, mem_powerset, mem_powersetCard]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega, by omega⟩, h2⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro J hJ hJt
      simp only [mem_filter] at hJ
      obtain ⟨-, -, h⟩ := hJ
      rw [hJt] at h
      exact ht h
  · intro J hJ
    simp only [coe_filter, Set.mem_ofPred_eq] at hJ
    simp only [coe_range, Set.mem_Iio]
    omega

end Count

/-! ### Perfect matchings in stars and cliques -/

section Matchings

variable {n : ℕ}

lemma HasPM.empty (G : Finset (Edge n)) : HasPM G ∅ :=
  ⟨∅, mem_pms.mpr ⟨by simp, by simp, by simp⟩, by simp⟩

lemma HasPM.union {G : Finset (Edge n)} {X Y : Finset (Fin n)} (hX : HasPM G X) (hY : HasPM G Y)
    (hd : Disjoint X Y) : HasPM G (X ∪ Y) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hX
  obtain ⟨M₂, hM₂, h₂⟩ := hY
  refine ⟨M₁ ∪ M₂, mem_pms.mpr ((mem_pms.mp hM₁).union (mem_pms.mp hM₂) hd), fun e he => ?_⟩
  rcases mem_union.mp he with he | he
  exacts [h₁ e he, h₂ e he]

lemma HasPM.pair {G : Finset (Edge n)} {a b : Fin n} (hab : a < b) (h : (⟨(a, b), hab⟩ : Edge n) ∈ G) :
    HasPM G {a, b} := by
  refine ⟨{sp a b}, mem_pms.mpr (isPM_sp hab.ne), fun e he => ?_⟩
  rw [mem_singleton] at he
  subst he
  have : sp a b = (a, b) := by simp [sp, hab]
  rw [this]
  exact ⟨hab, h⟩

/-- An even vertex set all of whose pairs are edges of `G` has a perfect matching in `G`. -/
theorem hasPM_of_complete {G : Finset (Edge n)} :
    ∀ k : ℕ, ∀ W : Finset (Fin n), W.card = 2 * k →
      (∀ a ∈ W, ∀ b ∈ W, ∀ h : a < b, (⟨(a, b), h⟩ : Edge n) ∈ G) → HasPM G W
  | 0, W, hW, _ => by
    rw [Nat.mul_zero, card_eq_zero] at hW
    subst hW; exact HasPM.empty G
  | k + 1, W, hW, hG => by
    classical
    obtain ⟨a, ha⟩ : W.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hb⟩ : (W.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    have hbW := mem_of_mem_erase hb
    have hba := ne_of_mem_erase hb
    set W' := (W.erase a).erase b
    have hW' : W'.card = 2 * k := by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega
    have ih := hasPM_of_complete k W' hW' fun x hx y hy h =>
      hG x (mem_of_mem_erase (mem_of_mem_erase hx)) y (mem_of_mem_erase (mem_of_mem_erase hy)) h
    have hpair : HasPM G {a, b} := by
      rcases lt_or_gt_of_ne hba with h | h
      · rw [pair_comm]; exact HasPM.pair h (hG b hbW a ha h)
      · exact HasPM.pair h (hG a ha b hbW h)
    have hd : Disjoint ({a, b} : Finset (Fin n)) W' := by
      rw [disjoint_left]
      intro v hv hv'
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (ne_of_mem_erase (mem_of_mem_erase hv')) rfl
      · exact (ne_of_mem_erase hv') rfl
    have heq : {a, b} ∪ W' = W := by
      ext v
      simp only [W', mem_union, mem_insert, mem_singleton, mem_erase]
      constructor
      · rintro ((rfl | rfl) | ⟨-, -, h⟩)
        exacts [ha, hbW, h]
      · intro hv
        by_cases h1 : v = a
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : v = b
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨h2, h1, hv⟩
    rw [← heq]
    exact hpair.union ih hd

/-- **Matchings in the star.**  If `A ⊆ [d]`, `S ∩ [d] = ∅`, `|S| ≤ |A|` and `|A| + |S|` is even,
then `A ∪ S` has a perfect matching using edges meeting `[d]`. -/
theorem hasPM_star {d : ℕ} : ∀ k : ℕ, ∀ A S : Finset (Fin n), S.card = k →
    (∀ v ∈ A, v.val < d) → (∀ v ∈ S, d ≤ v.val) → S.card ≤ A.card → Even (A.card + S.card) →
      HasPM (starE n d) (A ∪ S)
  | 0, A, S, hS, hA, _, _, hev => by
    classical
    rw [card_eq_zero] at hS
    subst hS
    rw [union_empty]
    obtain ⟨k, hk⟩ := hev
    refine hasPM_of_complete k A (by simp at hk; omega) fun a ha b _ h => ?_
    simp [starE, hA a ha]
  | k + 1, A, S, hS, hA, hSd, hle, hev => by
    classical
    obtain ⟨s, hs⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
    have has : a < s := Fin.lt_def.mpr (lt_of_lt_of_le (hA a ha) (hSd s hs))
    have ih := hasPM_star k (A.erase a) (S.erase s) (by rw [card_erase_of_mem hs]; omega)
      (fun v hv => hA v (mem_of_mem_erase hv)) (fun v hv => hSd v (mem_of_mem_erase hv))
      (by rw [card_erase_of_mem hs, card_erase_of_mem ha]; omega)
      (by rw [card_erase_of_mem hs, card_erase_of_mem ha]
          obtain ⟨j, hj⟩ := hev
          exact ⟨j - 1, by have := card_pos.mpr ⟨a, ha⟩; omega⟩)
    have hpair : HasPM (starE n d) {a, s} := HasPM.pair has (by simp [starE, hA a ha])
    have hd : Disjoint ({a, s} : Finset (Fin n)) (A.erase a ∪ S.erase s) := by
      rw [disjoint_left]
      intro v hv hv'
      simp only [mem_insert, mem_singleton] at hv
      simp only [mem_union, mem_erase] at hv'
      rcases hv with rfl | rfl
      · rcases hv' with ⟨h, -⟩ | ⟨-, h⟩
        · exact h rfl
        · have := hSd v h; have := hA v ha; omega
      · rcases hv' with ⟨-, h⟩ | ⟨h, -⟩
        · have := hSd v hs; have := hA v h; omega
        · exact h rfl
    have heq : {a, s} ∪ (A.erase a ∪ S.erase s) = A ∪ S := by
      ext v
      simp only [mem_union, mem_insert, mem_singleton, mem_erase]
      constructor
      · rintro ((rfl | rfl) | ⟨-, h⟩ | ⟨-, h⟩)
        exacts [Or.inl ha, Or.inr hs, Or.inl h, Or.inr h]
      · rintro (h | h)
        · by_cases h1 : v = a
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl ⟨h1, h⟩)
        · by_cases h1 : v = s
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr ⟨h1, h⟩)
    rw [← heq]
    exact hpair.union ih hd

end Matchings

/-! ### Equation `(pfexact)` -/

section Exact

variable {K : Type*} [Field K] {n : ℕ}

/-- **Equation `(pfexact)`, lower bound** (over any field).  For even `n, M, d` with
`d ≤ M ≤ n`, if `R(S_d, K_M) ≤ w` then `pfCnt n M d ≤ w`.  Lemma `le:rim` with `c = d`,
`r = M - d`, star first. -/
theorem pfexact_lower_cnt {M d w : ℕ} (hn : Even n) (hd : Even d) (hM : Even M) (hdM : d ≤ M)
    (hMn : M ≤ n)
    (h : CutLE (pfPoly K n) (coordSpace (starE n d)) (coordSpace (cliqueE n M)) w) :
    pfCnt n M d ≤ w := by
  classical
  have hr : Even (M - d) := by
    obtain ⟨a, ha⟩ := hM; obtain ⟨b, hb⟩ := hd; exact ⟨a - b, by omega⟩
  have htail : Even (n - (d + (M - d))) := by
    obtain ⟨a, ha⟩ := hM; obtain ⟨b, hb⟩ := hn; exact ⟨b - a, by omega⟩
  set 𝒜 := ((ctr n d).powerset ×ˢ (rim n d (M - d)).powerset).filter
    fun p => p.2.card ≤ p.1.card ∧ Even (p.1.card + p.2.card) with h𝒜def
  have hadm : ∀ p ∈ 𝒜, Admissible (starE n d) (cliqueE n M) d (M - d) p.1 p.2 := by
    rintro ⟨A, S⟩ hp
    simp only [h𝒜def, mem_filter, mem_product, mem_powerset] at hp
    obtain ⟨⟨hA, hS⟩, hle, hev⟩ := hp
    dsimp only at hA hS hle hev ⊢
    refine ⟨hA, hS, fun P hP hPc => ?_⟩
    have hPc' : ∀ v ∈ P, mate v ∈ P := fun v hv => by
      rw [← rimSwap_eq_mate hd (hS (hP hv))]; exact hPc v hv
    have hPev := even_card_of_closed hn hPc'
    have hPS := card_le_card hP
    have hSP : (S \ P).card = S.card - P.card := card_sdiff_of_subset hP
    have hAd := card_le_card hA
    rw [card_ctr_eq (n := n) (c := d) (by omega)] at hAd
    constructor
    · refine hasPM_star _ A (S \ P) rfl (fun v hv => mem_ctr.mp (hA hv))
        (fun v hv => (mem_rim.mp (hS (mem_sdiff.mp hv).1)).1) (by omega) ?_
      rw [hSP]
      rw [Nat.even_iff] at hev hPev ⊢
      omega
    · -- the complementary side is an even subset of `[M]`
      have himg : (S \ P).image (rimSwap d (M - d)) = (S \ P).image mate := by
        refine image_congr fun v hv => rimSwap_eq_mate hd (hS (mem_sdiff.mp hv).1)
      rw [himg]
      have hdisj : Disjoint (ctr n d \ A) ((S \ P).image mate) := by
        rw [disjoint_left]
        intro v hv hv'
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv'
        have h1 := mem_ctr.mp (mem_sdiff.mp hv).1
        have h2 := (mate_mem_rim hn hd hr).mpr (hS (mem_sdiff.mp hu).1)
        rw [mem_rim] at h2; omega
      have hcardimg : ((S \ P).image mate).card = (S \ P).card :=
        card_image_of_injective _ (mate_injective hn)
      have hcard : ((ctr n d \ A) ∪ (S \ P).image mate).card = (d - A.card) + (S.card - P.card) := by
        rw [card_union_of_disjoint hdisj, hcardimg, hSP, card_sdiff_of_subset hA,
          card_ctr_eq (by omega)]
      have hevW : Even ((ctr n d \ A) ∪ (S \ P).image mate).card := by
        rw [hcard]
        rw [Nat.even_iff] at hev hPev hd ⊢
        omega
      obtain ⟨k, hk⟩ := hevW
      refine hasPM_of_complete k _ (by omega) fun a ha b hb hab => ?_
      have hlt : ∀ v ∈ (ctr n d \ A) ∪ (S \ P).image mate, v.val < M := by
        intro v hv
        rcases mem_union.mp hv with hv | hv
        · have := mem_ctr.mp (mem_sdiff.mp hv).1; omega
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          have h2 := (mate_mem_rim hn hd hr).mpr (hS (mem_sdiff.mp hu).1)
          rw [mem_rim] at h2; omega
      simp [cliqueE, hlt b hb]
  have hinj : pfCnt n M d ≤ 𝒜.card := by
    unfold pfCnt
    refine card_le_card_of_injOn (fun I => (I.filter fun v => v.val < d,
      I.filter fun v => ¬ v.val < d)) ?_ ?_
    · intro I hI
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hI
      simp only [h𝒜def, coe_filter, mem_product, mem_powerset, Set.mem_ofPred_eq]
      refine ⟨⟨fun v hv => mem_ctr.mpr (mem_filter.mp hv).2, fun v hv => ?_⟩, hI.2.2, ?_⟩
      · have h1 := mem_lowSet.mp (hI.1 (mem_filter.mp hv).1)
        have h2 := (mem_filter.mp hv).2
        rw [mem_rim]; omega
      · rw [card_filter_add_card_filter_not]; exact hI.2.1
    · intro I _ J _ hIJ
      simp only [Prod.mk.injEq] at hIJ
      rw [← filter_union_filter_not_eq (fun v : Fin n => v.val < d) I,
        ← filter_union_filter_not_eq (fun v : Fin n => v.val < d) J, hIJ.1, hIJ.2]
  exact hinj.trans (card_le_of_admissible hd hr (by omega) htail 𝒜 hadm h)

/-- **Equation `(pfexact)`, upper bound.**  Over an infinite field (e.g. an algebraically closed
one), for even `n, M` and `d ≤ M ≤ n`: `R(S_d, K_M) ≤ ∑_{t ≤ d, t ≡ d} binom(M, t)`. -/
theorem pfexact_upper [Infinite K] {M d : ℕ} (hn : Even n) (hM : Even M) (hdM : d ≤ M)
    (hMn : M ≤ n) :
    CutLE (pfPoly K n) (coordSpace (starE n d)) (coordSpace (cliqueE n M)) (pfExact M d) :=
  pfCnt_eq hdM hMn ▸ pfexact_upper_cnt hn hM hdM hMn

/-- **Equation `(pfexact)`, lower bound** (over any field).  For even `n, M, d` with
`d ≤ M ≤ n`: if `R(S_d, K_M) ≤ w` then `∑_{t ≤ d, t ≡ d} binom(M, t) ≤ w`. -/
theorem pfexact_lower {M d w : ℕ} (hn : Even n) (hd : Even d) (hM : Even M) (hdM : d ≤ M)
    (hMn : M ≤ n)
    (h : CutLE (pfPoly K n) (coordSpace (starE n d)) (coordSpace (cliqueE n M)) w) :
    pfExact M d ≤ w :=
  pfCnt_eq (n := n) hdM hMn ▸ pfexact_lower_cnt hn hd hM hdM hMn h

end Exact

/-! ### Grouping by the clique-side endpoints: `R(Alt_n, K_M) ≤ 2^M` -/

section CliqueGroup

variable {K : Type*} [Field K] {n : ℕ}

/-- **Grouping by clique-side endpoints** (over any field): `R(Alt_n, K_M) ≤ 2^M`. -/
theorem cutLE_top_clique {M : ℕ} (hMn : M ≤ n) :
    CutLE (pfPoly K n) ⊤ (coordSpace (cliqueE n M)) (2 ^ M) := by
  classical
  intro Z m m' A B _ hB
  have hB' : ∀ j (e : Edge n), M ≤ e.1.2.val → B j e = 0 := fun j e he =>
    mem_coordSpace.mp (hB j) e (by simp [cliqueE]; omega)
  set S₀ : Set (Fin m ⊕ Fin m') := Set.range Sum.inl
  set za : Edge n → MvPolynomial (Fin m ⊕ Fin m') K :=
    fun e => C (Z e) + ∑ i, C (A i e) * X (Sum.inl i) with hza
  set β : Edge n → MvPolynomial (Fin m ⊕ Fin m') K :=
    fun e => ∑ j, C (B j e) * X (Sum.inr j) with hβ
  have hrestr : restr (pfPoly K n) Z A B = pfaff (altMat za + altMat β) univ := by
    rw [restr, aeval_pfPoly, ← altMat_add]
    rfl
  have hconst : ∀ (Sub : Subalgebra K (MvPolynomial (Fin m ⊕ Fin m') K)) (k : K), C k ∈ Sub :=
    fun Sub k => by rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
  have haltin : ∀ (Sub : Subalgebra K (MvPolynomial (Fin m ⊕ Fin m') K))
      (x : Edge n → MvPolynomial (Fin m ⊕ Fin m') K), (∀ e, x e ∈ Sub) →
      ∀ a b, altMat x a b ∈ Sub := by
    intro Sub x hx a b
    unfold altMat
    split_ifs
    · exact hx _
    · exact Subalgebra.neg_mem _ (hx _)
    · exact Subalgebra.zero_mem _
  rw [hrestr, pfaff_add]
  set Ms := lowSet n M
  have hvanish : ∀ I ∈ (univ : Finset (Fin n)).powerset, ¬ (univ \ I ⊆ Ms) →
      (-1 : MvPolynomial (Fin m ⊕ Fin m') K) ^ inv I (univ \ I) * pfaff (altMat za) I *
        pfaff (altMat β) (univ \ I) = 0 := by
    intro I _ hI
    obtain ⟨v, hv, hvM⟩ := not_subset.mp hI
    have hvM' : M ≤ v.val := by simp [Ms, mem_lowSet] at hvM; omega
    rw [pfaff_eq_zero_of_vertex hv, mul_zero]
    intro a b hab hab'
    refine altMat_eq_zero_of fun e he => ?_
    have : M ≤ e.1.2.val := by
      have hlt := Fin.lt_def.mp e.2
      have hab2 := Fin.lt_def.mp hab
      rcases hab' with rfl | rfl <;> rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1] at hlt <;> rw [h2] at hlt ⊢ <;> omega
    simp [hβ, hB' _ e this]
  rw [← sum_filter_of_ne (p := fun I => univ \ I ⊆ Ms) (fun I hI hne => by
    by_contra h; exact hne (hvanish I hI h))]
  refine (sep_of_sum _ (fun I => (-1) ^ inv I (univ \ I) * pfaff (altMat za) I)
    (fun I => pfaff (altMat β) (univ \ I)) (fun I _ => ?_) (fun I _ => ?_)).mono ?_
  · refine Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) ?_
    refine pfaff_mem _ fun a _ b _ _ => haltin _ za (fun e => ?_) a b
    exact Subalgebra.add_mem _ (hconst _ _)
      (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hconst _ _) (X_inl_mem i))
  · exact pfaff_mem _ fun a _ b _ _ => haltin _ β (fun e =>
      Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hconst _ _) (X_inr_mem j)) a b
  · rw [← card_lowSet (n := n) hMn, ← card_powerset]
    refine card_le_card_of_injOn (fun I => univ \ I) (fun I hI => ?_) (fun I _ J _ h => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq] at hI
      exact mem_powerset.mpr hI.2
    · have := congrArg (fun T => univ \ T) h
      simpa using this

end CliqueGroup

/-! ### Edge counts -/

section EdgeCount

variable {n : ℕ}

lemma card_edges_box {lo hi : ℕ} (hhi : hi ≤ n) :
    (univ.filter fun e : Edge n => lo ≤ e.1.1.val ∧ e.1.2.val < hi).card = (hi - lo).choose 2 := by
  rw [← card_stripBox, ← card_map ⟨edgePr, edgePr_injective⟩]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_stripBox]
  constructor
  · rintro ⟨e, ⟨h1, h2⟩, he⟩
    simp only [edgePr, Prod.mk.injEq] at he
    rw [← he.1, ← he.2]
    exact ⟨h1, Fin.lt_def.mp e.2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨(⟨a, by omega⟩, ⟨b, by omega⟩), Fin.lt_def.mpr h2⟩, ⟨h1, h3⟩, rfl⟩

lemma card_edge : Fintype.card (Edge n) = n.choose 2 := by
  have h := card_edges_box (n := n) (lo := 0) (hi := n) le_rfl
  rw [Nat.sub_zero] at h
  rw [← card_univ, ← h]
  congr 1
  ext e
  simp

lemma card_cliqueE {M : ℕ} (hMn : M ≤ n) : (cliqueE n M).card = M.choose 2 := by
  have h := card_edges_box (n := n) (lo := 0) hMn
  rw [Nat.sub_zero] at h
  rw [← h]
  congr 1

lemma card_starE (d : ℕ) :
    (starE n d).card + (n - d).choose 2 = n.choose 2 := by
  rw [← card_edges_box (n := n) (lo := d) (hi := n) le_rfl, ← card_edge, ← card_univ,
    ← card_filter_add_card_filter_not (s := univ) (fun e : Edge n => e.1.1.val < d)]
  congr 2
  ext e
  simp

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

end EdgeCount

/-! ### Binomial estimates -/

section Binomial

/-- If consecutive binomials grow by a factor `≥ 10/9` up to `k`, the partial row sum up to `k`
is at most `10` times its last term. -/
lemma geom_sum_choose9 (m : ℕ) : ∀ k : ℕ, (∀ s, s < k → 10 * (s + 1) ≤ 9 * (m - s)) →
    ∑ t ∈ range (k + 1), m.choose t ≤ 10 * m.choose k
  | 0, _ => by simp
  | k + 1, h => by
    have ih := geom_sum_choose9 m k fun s hs => h s (by omega)
    have hk := h k (by omega)
    have hpos : 0 < m - k := by omega
    have e := Nat.choose_succ_right_eq m k
    have hstep : 10 * m.choose k ≤ 9 * m.choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 10 * m.choose k * (m - k) = 10 * (m.choose (k + 1) * (k + 1)) := by rw [e]; ring
        _ = m.choose (k + 1) * (10 * (k + 1)) := by ring
        _ ≤ m.choose (k + 1) * (9 * (m - k)) := Nat.mul_le_mul_left _ hk
        _ = 9 * m.choose (k + 1) * (m - k) := by ring
    rw [sum_range_succ]
    omega

lemma pfExact_le_sum (M d : ℕ) : pfExact M d ≤ ∑ t ∈ range (d + 1), M.choose t := by
  unfold pfExact
  exact sum_le_sum fun t _ => by split_ifs <;> simp

lemma pfExact_le_two_pow {M d : ℕ} (hdM : d ≤ M) : pfExact M d ≤ 2 ^ M := by
  refine (pfExact_le_sum M d).trans ?_
  rw [← Nat.sum_range_choose]
  exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))

/-- One step along a line `x + y = const`: `C(x, z+1) ≤ C(x+1, z)` when
`(x - z)(x + 1 - z) ≤ (x + 1)(z + 1)`. -/
lemma choose_step {x z : ℕ} (hz : z ≤ x) (h : (x - z) * (x + 1 - z) ≤ (x + 1) * (z + 1)) :
    x.choose (z + 1) ≤ (x + 1).choose z := by
  have e1 := Nat.choose_succ_right_eq x z
  have e2 := Nat.choose_mul_succ_eq x z
  have hpos : 0 < (z + 1) * (x + 1 - z) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc x.choose (z + 1) * ((z + 1) * (x + 1 - z))
      = x.choose z * ((x - z) * (x + 1 - z)) := by rw [← mul_assoc, e1]; ring
    _ ≤ x.choose z * ((x + 1) * (z + 1)) := Nat.mul_le_mul_left _ h
    _ = (x + 1).choose z * ((z + 1) * (x + 1 - z)) := by
        rw [show x.choose z * ((x + 1) * (z + 1)) = (x.choose z * (x + 1)) * (z + 1) by ring, e2]
        ring

/-- Walking along the line `x + y = L`. -/
lemma choose_path (L : ℕ) : ∀ k x : ℕ, x + k + 1 ≤ L → L ≤ 2 * x + 1 →
    (∀ j, j < k → (2 * (x + j) + 1 - L) * (2 * (x + j) + 2 - L) ≤ (x + j + 1) * (L - (x + j))) →
    x.choose (L - x) ≤ (x + k).choose (L - x - k)
  | 0, x, _, _, _ => by simp
  | k + 1, x, h1, h2, h3 => by
    have ih := choose_path L k x (by omega) h2 fun j hj => h3 j (by omega)
    have hc := h3 k (by omega)
    have hz : L - x - (k + 1) ≤ x + k := by omega
    have hstep := choose_step hz (by
      have e1 : x + k - (L - x - (k + 1)) = 2 * (x + k) + 1 - L := by omega
      have e2 : x + k + 1 - (L - x - (k + 1)) = 2 * (x + k) + 2 - L := by omega
      have e3 : L - x - (k + 1) + 1 = L - (x + k) := by omega
      rw [e1, e2, e3]; exact hc)
    rw [show L - x - (k + 1) + 1 = L - x - k by omega] at hstep
    rw [show x + (k + 1) = x + k + 1 by ring]
    exact ih.trans hstep

/-- `C(x+1, y) ≤ 2 C(x, y)` when `2y ≤ x + 1`. -/
lemma choose_succ_le_two {x y : ℕ} (h : 2 * y ≤ x + 1) : (x + 1).choose y ≤ 2 * x.choose y := by
  have e := Nat.choose_mul_succ_eq x y
  have hpos : 0 < x + 1 - y := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (x + 1).choose y * (x + 1 - y) = x.choose y * (x + 1) := e.symm
    _ ≤ x.choose y * (2 * (x + 1 - y)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * x.choose y * (x + 1 - y) := by ring

/-- The path condition in the range `0.28 n ≤ x ≤ 0.72 n`. -/
lemma path_cond {n x : ℕ} (h1 : 100 * x ≤ 72 * n) (h2 : 28 * n ≤ 100 * x) (h3 : n + 1 ≤ 2 * x) :
    (2 * x + 1 - (n + 2)) * (2 * x + 2 - (n + 2)) ≤ (x + 1) * ((n + 2) - x) := by
  have e1 : 2 * x + 1 - (n + 2) = 2 * x - n - 1 := by omega
  have e2 : 2 * x + 2 - (n + 2) = 2 * x - n := by omega
  rw [e1, e2]
  have ha : ((2 * x - n - 1 : ℕ) : ℤ) = 2 * x - n - 1 := by omega
  have hb : ((2 * x - n : ℕ) : ℤ) = 2 * x - n := by omega
  have hc : ((n + 2 - x : ℕ) : ℤ) = n + 2 - x := by omega
  have hq : (0 : ℤ) ≤ (100 * x - 28 * n) * (72 * n - 100 * x) := by
    apply mul_nonneg <;> omega
  have key : ((2 * x - n - 1 : ℕ) : ℤ) * ((2 * x - n : ℕ) : ℤ) ≤
      ((x + 1 : ℕ) : ℤ) * ((n + 2 - x : ℕ) : ℤ) := by
    rw [ha, hb, hc]; push_cast; nlinarith
  exact_mod_cast key

end Binomial

/-! ### Real estimates -/

section RealEst

/-- Small cuts: `2^M ≤ 12000 β_n` when `M ≤ 0.685 n` and `n ≥ 20` (since `E(b₀) > 0.692`). -/
lemma two_pow_le_betaN {n M : ℕ} (hn : 20 ≤ n) (hM : 1000 * M ≤ 685 * n) :
    (2 : ℝ) ^ M ≤ 12000 * betaN n := by
  have hβ := (betaN_bounds hn).1
  have hE := Ef_b0_bounds.1
  have hN : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hsN : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hMr : (1000 : ℝ) * M ≤ 685 * n := by exact_mod_cast hM
  have h1 : (2 : ℝ) ^ M ≤ 2 ^ ((0.685 : ℝ) * n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ ((0.692 : ℝ) * n) ≤ 2 ^ (Ef b0 * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hsplit : (2 : ℝ) ^ ((0.692 : ℝ) * n) = 2 ^ ((0.685 : ℝ) * n) * 2 ^ ((0.007 : ℝ) * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hgrow : √(n : ℝ) ≤ 400 * (2 : ℝ) ^ ((0.007 : ℝ) * n) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hx := Real.add_one_le_exp (Real.log 2 * ((0.007 : ℝ) * n))
    have hl2 := Real.log_two_gt_d9
    have hsq : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  have hpos : (0 : ℝ) < 2 ^ ((0.685 : ℝ) * n) := by positivity
  have hpos' : (0 : ℝ) < 2 ^ ((0.007 : ℝ) * n) := by positivity
  have key : (2 : ℝ) ^ M * √n ≤ 400 * 2 ^ (Ef b0 * n) := by
    calc (2 : ℝ) ^ M * √n ≤ 2 ^ ((0.685 : ℝ) * n) * (400 * 2 ^ ((0.007 : ℝ) * n)) :=
          mul_le_mul h1 hgrow hsN.le hpos.le
      _ = 400 * 2 ^ ((0.692 : ℝ) * n) := by rw [hsplit]; ring
      _ ≤ 400 * 2 ^ (Ef b0 * n) := by linarith
  have hb : 400 * (2 : ℝ) ^ (Ef b0 * n) / √n ≤ 12000 * betaN n := by
    have : (1 / 30) * (2 : ℝ) ^ (Ef b0 * n) / √n * 12000 = 400 * 2 ^ (Ef b0 * n) / √n := by ring
    linarith
  calc (2 : ℝ) ^ M = (2 : ℝ) ^ M * √n / √n := by field_simp
    _ ≤ 400 * 2 ^ (Ef b0 * n) / √n := by gcongr
    _ ≤ _ := hb

lemma b0_sq : b0 ^ 2 = 1 / 2 := by
  rw [b0_eq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Floor facts for `⌊b₀ n⌋` and `⌊a₀ n⌋`. -/
lemma floor_facts (n : ℕ) :
    10000 * ⌊b0 * n⌋₊ ≤ 7072 * n ∧ 7071 * n < 10000 * ⌊b0 * n⌋₊ + 10000 ∧
      ⌊a0 * n⌋₊ + ⌊b0 * n⌋₊ ≤ n ∧ n ≤ ⌊a0 * n⌋₊ + ⌊b0 * n⌋₊ + 1 := by
  have hb1 := b0_gt
  have hb2 := b0_lt
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbn : 0 ≤ b0 * n := by positivity
  have han : 0 ≤ a0 * n := by unfold a0; nlinarith
  have hB1 : (⌊b0 * n⌋₊ : ℝ) ≤ b0 * n := Nat.floor_le hbn
  have hB2 : b0 * n < ⌊b0 * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hA1 : (⌊a0 * n⌋₊ : ℝ) ≤ a0 * n := Nat.floor_le han
  have hA2 : a0 * n < ⌊a0 * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have ha : a0 * n = n - b0 * n := by unfold a0; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (10000 * ⌊b0 * n⌋₊ : ℝ) ≤ 7072 * n := by nlinarith
    exact_mod_cast this
  · have : (7071 * n : ℝ) < 10000 * ⌊b0 * n⌋₊ + 10000 := by nlinarith
    exact_mod_cast this
  · have : (⌊a0 * n⌋₊ + ⌊b0 * n⌋₊ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have : (n : ℝ) < ⌊a0 * n⌋₊ + ⌊b0 * n⌋₊ + 2 := by linarith
    have : n < ⌊a0 * n⌋₊ + ⌊b0 * n⌋₊ + 2 := by exact_mod_cast this
    omega

/-- If `2 (M-2)(M-3) < n(n-1)` then `M - 3 ≤ ⌊b₀ n⌋`. -/
lemma sub_three_le_floor {n M : ℕ} (h : 2 * ((M - 2) * (M - 3)) < n * (n - 1)) :
    M - 3 ≤ ⌊b0 * n⌋₊ := by
  apply Nat.le_floor
  have h1 : 2 * ((M - 3) * (M - 3)) < n * n := by
    have : (M - 3) * (M - 3) ≤ (M - 2) * (M - 3) := Nat.mul_le_mul_right _ (by omega)
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
    omega
  have h1' : (2 : ℝ) * ((M - 3 : ℕ) * (M - 3 : ℕ)) < n * n := by exact_mod_cast h1
  have hb := b0_sq
  have hb0 : 0 < b0 := by have := b0_gt; linarith
  by_contra hc
  push Not at hc
  have hnn : (0 : ℝ) ≤ b0 * n := by positivity
  have : (b0 * n) * (b0 * n) ≤ ((M - 3 : ℕ) : ℝ) * ((M - 3 : ℕ) : ℝ) :=
    mul_le_mul hc.le hc.le hnn (by positivity)
  nlinarith

lemma one_le_betaN (n : ℕ) : 1 ≤ betaN n := by
  unfold betaN
  apply Nat.choose_pos
  apply Nat.floor_le_floor
  have := b0_gt
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold a0; nlinarith

end RealEst

/-! ### Prescribed cuts: Theorem `th:pf` (A), upper bounds

For a cut `(N - v, v)` with `2v ≤ N` let `M` be the least even number with `v ≤ binom(M, 2)`,
so that `K_M` contains a coordinate space of dimension `v` and `binom(M-2, 2) < v`.

* If `M ≤ 0.685 n`: grouping by the clique-side endpoints gives rank `≤ 2^M ≤ 12000 β_n`
  (`cutLE_top_clique`, `two_pow_le_betaN`), with the large space arbitrary.
* If `M > 0.685 n`: put `d = n + 2 - M`.  The edges missing `S_d` lie inside `[d, n)`, a set of
  `M - 2` vertices, so `S_d` has at least `N - binom(M-2, 2) > N - v` coordinates.  By `(pfexact)`
  the rank is at most `pfExact M d ≤ 10 binom(M, d)` (consecutive binomial ratios `≤ 9/10`).
  Along the line `x + y = n + 2` the binomial `binom(x, y)` increases while
  `5x² - 5xn + n² ≤ 0`, i.e. for `0.28 n ≤ x ≤ 0.72 n` (this replaces the monotonicity of `E` on
  `[0.69, b₀]`), and `M ≤ ⌊b₀ n⌋ + 3` because `binom(M-2,2) < v ≤ N/2`.  So
  `binom(M, d) ≤ binom(⌊b₀n⌋ + 3, n - 1 - ⌊b₀n⌋) ≤ 8 binom(⌊b₀n⌋, n - 1 - ⌊b₀n⌋) ≤ β_n`, since
  `⌊a₀ n⌋ ∈ {n - 1 - ⌊b₀n⌋, n - ⌊b₀n⌋}` lies below the middle.  Hence the rank is `≤ 80 β_n`
  for `n ≥ 1000`.
* Always the rank is `≤ 2^M ≤ 2^n`, which covers `n < 1000` with the constant `12000 · 2^1000`.

The argument is purely combinatorial except for the lower bound on `β_n` used in the first case
(`betaN_bounds`). -/

section Prescribed

variable {n : ℕ}

/-- The core construction for a cut `(N - v, v)`, `2v ≤ N`. -/
theorem cut_core (K : Type*) [Field K] [Infinite K] (hn : Even n) (hn2 : 2 ≤ n) {v : ℕ}
    (hv : 2 * v ≤ n.choose 2) :
    ∃ Gs Gb : Finset (Edge n), Gs.card = v ∧ Gb.card = n.choose 2 - v ∧ ∃ w : ℕ, w ≤ 2 ^ n ∧
      CutLE (pfPoly K n) (coordSpace Gb) (coordSpace Gs) w ∧
      (1000 ≤ n → (w : ℝ) ≤ 12000 * betaN n) := by
  classical
  have hex : ∃ k, v ≤ (2 * k).choose 2 :=
    ⟨n / 2, by rw [Nat.mul_div_cancel' hn.two_dvd]; omega⟩
  set k := Nat.find hex with hkdef
  have hk : v ≤ (2 * k).choose 2 := Nat.find_spec hex
  have hmin : ∀ j < k, ¬ v ≤ (2 * j).choose 2 := fun j hj => Nat.find_min hex hj
  have hkn : 2 * k ≤ n := by
    have : k ≤ n / 2 := Nat.find_min' hex (by rw [Nat.mul_div_cancel' hn.two_dvd]; omega)
    omega
  set M := 2 * k with hMdef
  have hMev : Even M := even_two_mul k
  obtain ⟨Gs, hGs, hGsc⟩ := exists_subset_card_eq (s := cliqueE n M) (n := v)
    (by rw [card_cliqueE hkn]; exact hk)
  have hN : (univ : Finset (Edge n)).card = n.choose 2 := by rw [card_univ, card_edge]
  have h2M : (2 : ℕ) ^ M ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hkn
  by_cases hA : 1000 * M ≤ 685 * n
  · -- small cut: group by the clique-side endpoints
    obtain ⟨Gb, -, hGbc⟩ := exists_subset_card_eq (s := (univ : Finset (Edge n)))
      (n := n.choose 2 - v) (by rw [hN]; omega)
    refine ⟨Gs, Gb, hGsc, hGbc, 2 ^ M, h2M,
      (cutLE_top_clique hkn).mono le_top (coordSpace_mono hGs) le_rfl, fun hn1 => ?_⟩
    have := two_pow_le_betaN (by omega : 20 ≤ n) hA
    exact_mod_cast this
  · -- large cut: the exact formula
    push Not at hA
    obtain ⟨l, hl⟩ := hn
    have hk1 : 1 ≤ k := by omega
    have hdM : n + 2 - M ≤ M := by omega
    set d := n + 2 - M with hddef
    have hsmall : (M - 2).choose 2 < v := by
      have := hmin (k - 1) (by omega)
      rw [show 2 * (k - 1) = M - 2 by omega] at this
      omega
    have hcardS := card_starE (n := n) d
    rw [show n - d = M - 2 by omega] at hcardS
    obtain ⟨Gb, hGb, hGbc⟩ := exists_subset_card_eq (s := starE n d) (n := n.choose 2 - v)
      (by omega)
    refine ⟨Gs, Gb, hGsc, hGbc, pfExact M d,
      (pfExact_le_two_pow hdM).trans h2M,
      (pfexact_upper ⟨l, hl⟩ hMev hdM hkn).mono (coordSpace_mono hGb) (coordSpace_mono hGs)
        le_rfl, fun hn1 => ?_⟩
    -- numerics
    obtain ⟨f1, f2, f3, f4⟩ := floor_facts n
    set B := ⌊b0 * n⌋₊ with hBdef
    set A := ⌊a0 * n⌋₊ with hAdef
    have hMB : M ≤ B + 3 := by
      have e1 := two_mul_choose_two (M - 2)
      have e2 := two_mul_choose_two n
      have : 2 * ((M - 2) * (M - 2 - 1)) < n * (n - 1) := by omega
      have := sub_three_le_floor (n := n) (M := M) (by
        rw [show M - 3 = M - 2 - 1 by omega]; exact this)
      omega
    set y := n - 1 - B with hydef
    -- (B1) the partial row sum
    have hB1 : pfExact M d ≤ 10 * M.choose d :=
      (pfExact_le_sum M d).trans (geom_sum_choose9 M d fun s hs => by omega)
    -- (B2) walking along `x + y = n + 2`
    have hB2 : M.choose d ≤ (B + 3).choose y := by
      have hp := choose_path (n + 2) (B + 3 - M) M (by omega) (by omega) fun j hj =>
        path_cond (n := n) (x := M + j) (by omega) (by omega) (by omega)
      rw [show M + (B + 3 - M) = B + 3 by omega,
        show n + 2 - M - (B + 3 - M) = y by omega] at hp
      exact hp
    -- (B3) three unit steps of the top index
    have hB3 : (B + 3).choose y ≤ 8 * B.choose y := by
      have s1 : (B + 3).choose y ≤ 2 * (B + 2).choose y := choose_succ_le_two (by omega)
      have s2 : (B + 2).choose y ≤ 2 * (B + 1).choose y := choose_succ_le_two (by omega)
      have s3 : (B + 1).choose y ≤ 2 * B.choose y := choose_succ_le_two (by omega)
      omega
    -- (B4) compare with `β_n`
    have hB4 : B.choose y ≤ betaN n := by
      unfold betaN
      rw [← hBdef, ← hAdef]
      rcases (show A = y ∨ A = y + 1 by omega) with h | h
      · rw [h]
      · rw [h]; exact Nat.choose_le_succ_of_lt_half_left (by omega)
    have : pfExact M d ≤ 80 * betaN n := by omega
    have h' : (pfExact M d : ℝ) ≤ 80 * betaN n := by exact_mod_cast this
    have hb : (0 : ℝ) ≤ betaN n := Nat.cast_nonneg _
    linarith

/-- Absorbing `n < 1000` into the constant. -/
lemma small_n_bound {w : ℕ} (hw1 : w ≤ 2 ^ n) (hw2 : 1000 ≤ n → (w : ℝ) ≤ 12000 * betaN n) :
    (w : ℝ) ≤ 12000 * 2 ^ (1000 : ℕ) * betaN n := by
  have hb : (1 : ℝ) ≤ betaN n := by exact_mod_cast one_le_betaN n
  have hw1' : (w : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hw1
  set P : ℝ := (2 : ℝ) ^ (1000 : ℕ)
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  by_cases h : 1000 ≤ n
  · have h1 := hw2 h
    clear_value P
    nlinarith
  · have h2 : (2 : ℝ) ^ n ≤ P := pow_le_pow_right₀ (by norm_num) (by omega)
    clear_value P
    nlinarith

/-- **Theorem `th:pf` (A), upper bound for prescribed cuts.**  There is an absolute constant `C`
such that for every even `n ≥ 2`, every `0 ≤ j ≤ N = binom(n, 2)` and every infinite field `K`
(in particular every algebraically closed one), there are subspaces `U, V ⊆ Alt_n(K)` with
`dim U = j`, `dim V = N - j` and `R(U, V) ≤ C β_n`.  Hence `m(j, N - j) = O(β_n)` for all `j`. -/
theorem prescribed_cut_upper : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Even n →
    ∀ j ≤ Fintype.card (Edge n), ∀ (K : Type*) [Field K] [Infinite K],
      ∃ U V : Submodule K (Edge n → K), Module.finrank K U = j ∧
        Module.finrank K V = Fintype.card (Edge n) - j ∧
        ∃ w : ℕ, CutLE (pfPoly K n) U V w ∧ (w : ℝ) ≤ C * betaN n := by
  refine ⟨12000 * 2 ^ (1000 : ℕ), fun n hn2 hn j hj K _ _ => ?_⟩
  have hbound : ∀ w : ℕ, w ≤ 2 ^ n → (1000 ≤ n → (w : ℝ) ≤ 12000 * betaN n) →
      (w : ℝ) ≤ 12000 * 2 ^ (1000 : ℕ) * betaN n := fun w hw1 hw2 => small_n_bound hw1 hw2
  rw [card_edge] at hj ⊢
  by_cases hjs : 2 * j ≤ n.choose 2
  · obtain ⟨Gs, Gb, hGs, hGb, w, hw1, hcut, hw2⟩ := cut_core K hn hn2 hjs
    exact ⟨coordSpace Gs, coordSpace Gb, by rw [finrank_coordSpace, hGs],
      by rw [finrank_coordSpace, hGb], w, hcut.symm, hbound w hw1 hw2⟩
  · obtain ⟨Gs, Gb, hGs, hGb, w, hw1, hcut, hw2⟩ :=
      cut_core K hn hn2 (v := n.choose 2 - j) (by omega)
    exact ⟨coordSpace Gb, coordSpace Gs, by rw [finrank_coordSpace, hGb]; omega,
      by rw [finrank_coordSpace, hGs], w, hcut, hbound w hw1 hw2⟩

/-- **Theorem `th:pf` (A), upper bound for the half cut.**  `m(h, h) = O(β_n)`, `h = ⌊N/2⌋`. -/
theorem half_cut_upper : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Even n → ∀ (K : Type*) [Field K] [Infinite K],
    ∃ U V : Submodule K (Edge n → K), Module.finrank K U = Fintype.card (Edge n) / 2 ∧
      Module.finrank K V = Fintype.card (Edge n) / 2 ∧
      ∃ w : ℕ, CutLE (pfPoly K n) U V w ∧ (w : ℝ) ≤ C * betaN n := by
  refine ⟨12000 * 2 ^ (1000 : ℕ), fun n hn2 hn K _ _ => ?_⟩
  rw [card_edge]
  obtain ⟨Gs, Gb, hGs, hGb, w, hw1, hcut, hw2⟩ :=
    cut_core K hn hn2 (v := n.choose 2 / 2) (by omega)
  obtain ⟨Gb', hGb', hGb'c⟩ := exists_subset_card_eq (s := Gb) (n := n.choose 2 / 2)
    (by rw [hGb]; omega)
  refine ⟨coordSpace Gb', coordSpace Gs, by rw [finrank_coordSpace, hGb'c],
    by rw [finrank_coordSpace, hGs], w, hcut.mono (coordSpace_mono hGb') le_rfl le_rfl, ?_⟩
  exact small_n_bound hw1 hw2

/-- `prescribed_cut_upper` for algebraically closed fields, as stated in the paper. -/
theorem prescribed_cut_upper_algClosed : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Even n →
    ∀ j ≤ Fintype.card (Edge n), ∀ (K : Type*) [Field K] [IsAlgClosed K],
      ∃ U V : Submodule K (Edge n → K), Module.finrank K U = j ∧
        Module.finrank K V = Fintype.card (Edge n) - j ∧
        ∃ w : ℕ, CutLE (pfPoly K n) U V w ∧ (w : ℝ) ≤ C * betaN n := by
  obtain ⟨C, hC⟩ := prescribed_cut_upper
  exact ⟨C, fun n hn2 hn j hj K _ _ => hC n hn2 hn j hj K⟩

/-- `half_cut_upper` for algebraically closed fields, as stated in the paper. -/
theorem half_cut_upper_algClosed : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Even n →
    ∀ (K : Type*) [Field K] [IsAlgClosed K],
    ∃ U V : Submodule K (Edge n → K), Module.finrank K U = Fintype.card (Edge n) / 2 ∧
      Module.finrank K V = Fintype.card (Edge n) / 2 ∧
      ∃ w : ℕ, CutLE (pfPoly K n) U V w ∧ (w : ℝ) ≤ C * betaN n := by
  obtain ⟨C, hC⟩ := half_cut_upper
  exact ⟨C, fun n hn2 hn K _ _ => hC n hn2 hn K⟩

end Prescribed

end DetOrbit

