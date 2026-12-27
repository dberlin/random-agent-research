module

public import AffineMem.Stability

/-! # The quantitative obstruction, assembled -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Tools

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Product laws are close when the factors are. -/
theorem l1_prod_le {G : Type*} [Fintype G] : ∀ (r : ℕ) (P Q : Fin r → G → ℝ),
    (∀ i, IsLaw (P i)) → (∀ i, IsLaw (Q i)) →
    l1 (fun v : Fin r → G => ∏ i, P i (v i)) (fun v => ∏ i, Q i (v i)) ≤ ∑ i, l1 (P i) (Q i)
  | 0, P, Q, _, _ => by simp [l1]
  | r + 1, P, Q, hP, hQ => by
    have ih := l1_prod_le r (fun i => P i.succ) (fun i => Q i.succ) (fun i => hP _) (fun i => hQ _)
    have p1 : ∑ v : Fin r → G, ∏ i, P (Fin.succ i) (v i) = 1 :=
      (prod_pushLaw_isLaw fun i => hP (Fin.succ i)).sum_one
    unfold l1
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => G)), Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    have e : ∀ (a : G) (v : Fin r → G),
        |(∏ i, P i (Fin.consEquiv (fun _ : Fin (r + 1) => G) (a, v) i)) -
          ∏ i, Q i (Fin.consEquiv (fun _ : Fin (r + 1) => G) (a, v) i)| ≤
        |P 0 a - Q 0 a| * ∏ i, P (Fin.succ i) (v i) +
          Q 0 a * |∏ i, P (Fin.succ i) (v i) - ∏ i, Q (Fin.succ i) (v i)| := by
      intro a v
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
      have h1 : 0 ≤ ∏ i, P (Fin.succ i) (v i) := Finset.prod_nonneg fun i _ => (hP _).nonneg _
      have h2 := (hQ 0).nonneg a
      rw [← abs_of_nonneg h1, ← abs_of_nonneg h2, ← abs_mul, ← abs_mul, abs_of_nonneg h1,
        abs_of_nonneg h2]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun v _ => e a v).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p1, mul_one]
    rw [← Finset.sum_mul, (hQ 0).sum_one, one_mul]
    exact add_le_add le_rfl ih

/-- Decoding: at most `|B|` outcomes carry all but `H(P) - H(f(P))` of the mass. -/
theorem decode {P : A → ℝ} (hP : IsLaw P) (f : A → B) :
    ∃ D : Finset A, D.card ≤ Fintype.card B ∧
      1 - (entropyBits P - entropyBits (pushLaw f P)) ≤ ∑ u ∈ D, P u := by
  classical
  obtain ⟨u0, _⟩ := exists_pos_of_isLaw hP
  have hd : ∀ b, ∃ u, ∀ u', f u' = b → f u = b ∧ P u' ≤ P u := by
    intro b
    by_cases hb : (univ.filter fun u => f u = b).Nonempty
    · obtain ⟨u, hu, hm⟩ := Finset.exists_max_image _ P hb
      simp only [mem_filter, mem_univ, true_and] at hu hm
      exact ⟨u, fun u' h => ⟨hu, hm u' h⟩⟩
    · refine ⟨u0, fun u' h => (hb ⟨u', by simp [h]⟩).elim⟩
  choose d hd using hd
  let I : Finset B := univ.image f
  have hdinj : Set.InjOn d I := by
    intro b hb b' hb' h
    simp only [I, coe_image, Set.mem_image, mem_coe, mem_univ, true_and] at hb hb'
    obtain ⟨u, rfl⟩ := hb
    obtain ⟨u', rfl⟩ := hb'
    rw [← (hd _ u rfl).1, ← (hd _ u' rfl).1, h]
  refine ⟨I.image d, Finset.card_image_le.trans (Finset.card_le_univ _), ?_⟩
  rw [Finset.sum_image hdinj]
  have hH := Hr_eq (R := P) f
  unfold Hr at hH
  have hl := log_two_pos'
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  -- pointwise
  have hterm : ∀ u, P u - P u * (P (d (f u)) / pushLaw f P (f u)) ≤
      -(P u * Real.log (P u)) + P u * Real.log (pushLaw f P (f u)) := by
    intro u
    rcases (hP.nonneg u).eq_or_lt with h | h
    · rw [← h]; simp
    · have hL : 0 < pushLaw f P (f u) := lt_of_lt_of_le h (le_pushLaw f hP.nonneg u)
      have h1 := Real.log_le_sub_one_of_pos (div_pos h hL)
      rw [Real.log_div h.ne' hL.ne'] at h1
      have h2 : P u / pushLaw f P (f u) ≤ P (d (f u)) / pushLaw f P (f u) :=
        div_le_div_of_nonneg_right (hd _ u rfl).2 hL.le
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans (sub_le_sub_right h2 1)) h.le]
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ univ) => hterm u
  have hfib : ∑ u, P u * (P (d (f u)) / pushLaw f P (f u)) ≤ ∑ b ∈ I, P (d b) := by
    have e := sum_pushLaw_mul f P (fun b => P (d b) / pushLaw f P b)
    rw [← e, ← Finset.sum_subset (Finset.subset_univ I)]
    · refine Finset.sum_le_sum fun b _ => ?_
      rcases (pushLaw_nonneg f hP.nonneg b).eq_or_lt with h | h
      · rw [← h, zero_mul]; exact hP.nonneg _
      · rw [mul_div_cancel₀ _ h.ne']
    · intro b _ hb
      rw [ent_pushLaw_notMem_range P (fun ⟨u, hu⟩ => hb (by simp [I, ← hu])), zero_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hP.sum_one,
    Finset.sum_neg_distrib] at hsum
  have hE : Real.log 2 * (entropyBits P - entropyBits (pushLaw f P)) =
      -∑ u, P u * Real.log (P u) + ∑ u, P u * Real.log (pushLaw f P (f u)) := by
    rw [hH]; unfold entropyBits; field_simp; ring
  have h0 : 0 ≤ entropyBits P - entropyBits (pushLaw f P) := by
    have := Hr_comp_le hP (fun u => u) f
    rw [Hr_id] at this
    unfold Hr at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hl1 h0]

omit [Fintype A] in
theorem sum_unifOn_le (S : Set A) (D : Finset A) :
    ∑ x ∈ D, unifOn S x ≤ (D.card : ℝ) / S.ncard := by
  rw [div_eq_mul_inv, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  unfold unifOn
  split_ifs
  · exact le_rfl
  · positivity

end Tools

section Main

variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem sum_split3 {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (E : Finset ι)
    (hE : ∀ l, l ∈ E ↔ l ≠ i ∧ l ≠ j ∧ l ≠ k) (F : ι → M) :
    ∑ l, F l = F i + (F j + (F k + ∑ l ∈ E, F l)) := by
  have : E = ((univ.erase i).erase j).erase k := by
    ext l; rw [hE]; simp only [mem_erase, mem_univ, and_true]; tauto
  rw [this, Finset.add_sum_erase _ _ (by simp [hjk.symm, hik.symm]),
    Finset.add_sum_erase _ _ (by simp [hij.symm]), Finset.add_sum_erase _ _ (mem_univ i)]

/-- Grouping: the correlation of `(Z_k, Z_j, ∑ rest)` is at most the total correlation of the
subfamily omitting `Z_i`. -/
theorem triple_corr {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Ω → ℝ} (hR : IsLaw R)
    (Z : ι → Ω → G) (h0 : ∀ ω, R ω ≠ 0 → ∑ i, Z i ω = 0) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (E : Finset ι) (hE : ∀ l, l ∈ E ↔ l ≠ i ∧ l ≠ j ∧ l ≠ k) :
    Hr R (Z k) + Hr R (Z j) + Hr R (fun ω => ∑ l ∈ E, Z l ω) -
        Hr R (fun ω => (Z k ω, Z j ω, ∑ l ∈ E, Z l ω)) ≤
      ∑ l, Hr R (Z l) - Hr R (Z i) - Hr R (fun ω l => Z l ω) := by
  classical
  have h1 := Hr_submod hR (fun ω (l : E) => Z l ω) (fun v : E → G => ∑ l, v l)
    (fun ω => (Z k ω, Z j ω))
  have e1 : ∀ ω, ∑ l : E, Z l ω = ∑ l ∈ E, Z l ω := fun ω =>
    Finset.sum_coe_sort E (fun l => Z l ω)
  simp only [e1] at h1
  have e2 : Hr R (fun ω => (∑ l ∈ E, Z l ω, (Z k ω, Z j ω))) =
      Hr R (fun ω => (Z k ω, Z j ω, ∑ l ∈ E, Z l ω)) :=
    Hr_injective (fun ω => (Z k ω, Z j ω, ∑ l ∈ E, Z l ω))
      (g := fun p : G × G × G => (p.2.2, (p.1, p.2.1))) (by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
        simp only [Prod.mk.injEq] at h ⊢
        tauto)
  have h2 : Hr R (fun ω l => Z l ω) ≤
      Hr R (fun ω => ((fun l : E => Z l ω), (Z k ω, Z j ω))) := by
    refine Hr_le_of_det hR _ _ (fun p l => if l = k then p.2.1 else if l = j then p.2.2 else
      if h : l ∈ E then p.1 ⟨l, h⟩ else p.2.1 + p.2.2 + ∑ l, p.1 l) fun ω hω => ?_
    funext l
    by_cases hk : l = k
    · simp [hk]
    by_cases hj : l = j
    · simp [hj, hjk]
    by_cases hl : l ∈ E
    · simp [hk, hj, hl]
    · have : l = i := by
        by_contra h; exact hl ((hE l).2 ⟨h, hj, hk⟩)
      subst this
      simp only [hk, hj, hl, ↓reduceIte, ↓reduceDIte]
      rw [e1]
      have hs := h0 ω hω
      rw [sum_split3 hij hik hjk E hE (fun l => Z l ω)] at hs
      calc Z l ω = Z l ω + (Z l ω + (Z j ω + (Z k ω + ∑ l ∈ E, Z l ω))) := by rw [hs, add_zero]
        _ = (Z l ω + Z l ω) + (Z k ω + Z j ω + ∑ l ∈ E, Z l ω) := by abel
        _ = _ := by rw [bin_add_self, zero_add]
  have h3 := Hr_pi_le hR (fun l : E => Z l)
  rw [Finset.sum_coe_sort E (fun l => Hr R (Z l))] at h3
  have h4 := sum_split3 hij hik hjk E hE (fun l => Hr R (Z l))
  rw [e2] at h1
  linarith

/-- The explicit tolerance. -/
noncomputable def stabEps (r : ℕ) : ℝ := 1 / (2 ^ 22 * (r : ℝ) ^ 5)

theorem stabEps_pos {r : ℕ} (hr : 2 ≤ r) : 0 < stabEps r := by
  unfold stabEps
  have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  positivity

/-- **Quantitative obstruction.**  For `r ≥ 2` let `Z_0 + ⋯ + Z_r = 0` in a finite binary space and
let `f` be a label with `2^n` values.  If the entropy defect in (9), the conditional entropy given the
label and the defect of the label from uniform are all at most `stabEps r`, then `r ∣ n`. -/
theorem stability {r : ℕ} (hr : 2 ≤ r) {R : Ω → ℝ} (hR : IsLaw R) (Z : Fin (r + 1) → Ω → G)
    (h0 : ∀ ω, R ω ≠ 0 → ∑ i, Z i ω = 0) {n : ℕ} (f : (Fin (r + 1) → G) → Fin (2 ^ n))
    (h1 : ∑ i, Hr R (Z i) - ((r : ℝ) + 1) / r * Hr R (fun ω i => Z i ω) ≤ stabEps r)
    (h2 : Hr R (fun ω i => Z i ω) - Hr R (fun ω => f (fun i => Z i ω)) ≤ stabEps r)
    (h3 : (n : ℝ) - Hr R (fun ω => f (fun i => Z i ω)) ≤ stabEps r) : r ∣ n := by
  classical
  by_contra hdiv
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0 : ℝ) < r := by linarith
  set ε := stabEps r with hε
  have hε0 : 0 < ε := stabEps_pos hr
  set U : Ω → Fin (r + 1) → G := fun ω i => Z i ω with hU
  set S := ∑ i, Hr R (Z i) with hS
  -- each omitted-index correlation is nonnegative
  have hdet : ∀ i, Hr R U ≤ S - Hr R (Z i) := by
    intro i
    have a1 : Hr R U ≤ Hr R (fun ω (l : {l // l ≠ i}) => Z l ω) := by
      refine Hr_le_of_det hR _ _ (fun v l => if h : l ≠ i then v ⟨l, h⟩ else ∑ l, v l)
        fun ω hω => ?_
      funext l
      by_cases hl : l ≠ i
      · simp [hl, U]
      · push Not at hl
        subst hl
        simp only [U, ne_eq, not_true_eq_false, ↓reduceDIte]
        have hs := h0 ω hω
        rw [← Finset.add_sum_erase _ _ (mem_univ l)] at hs
        have e : ∑ x : {x // x ≠ l}, Z x ω = ∑ x ∈ univ.erase l, Z x ω := by
          rw [← Finset.sum_subtype (univ.erase l) (fun x => by simp) (fun x => Z x ω)]
        rw [e]
        calc Z l ω = Z l ω + (Z l ω + ∑ x ∈ univ.erase l, Z x ω) := by rw [hs, add_zero]
          _ = _ := by rw [← add_assoc, bin_add_self, zero_add]
    have a2 := Hr_pi_le hR (fun l : {l // l ≠ i} => Z l)
    have e : ∑ x : {x // x ≠ i}, Hr R (Z x) = ∑ x ∈ univ.erase i, Hr R (Z x) := by
      rw [← Finset.sum_subtype (univ.erase i) (fun x => by simp) (fun x => Hr R (Z x))]
    rw [e] at a2
    have a3 := Finset.add_sum_erase _ (fun x => Hr R (Z x)) (mem_univ i)
    linarith
  -- their sum is `r` times the defect
  have hk : ∀ i, S - Hr R (Z i) - Hr R U ≤ r * ε := by
    intro i
    have a1 : S - Hr R (Z i) - Hr R U ≤ ∑ i, (S - Hr R (Z i) - Hr R U) :=
      Finset.single_le_sum (f := fun i => S - Hr R (Z i) - Hr R U)
        (fun i _ => by linarith [hdet i]) (mem_univ i)
    have a2 : ∑ i, (S - Hr R (Z i) - Hr R U) = r * (S - ((r : ℝ) + 1) / r * Hr R U) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← hS]; push_cast; field_simp; ring
    rw [a2] at a1
    exact a1.trans (mul_le_mul_of_nonneg_left h1 hrp.le)
  -- numerics
  set q := √(r * ε) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqle : q ≤ 1 / (2 ^ 11 * (r : ℝ) ^ 2) := by
    rw [hq]
    apply Real.sqrt_le_iff.2 ⟨by positivity, le_of_eq ?_⟩
    rw [hε]; unfold stabEps; field_simp
  have hqr : q * (r : ℝ) ^ 2 ≤ 1 / 2 ^ 11 := by
    calc q * (r : ℝ) ^ 2 ≤ 1 / (2 ^ 11 * (r : ℝ) ^ 2) * (r : ℝ) ^ 2 := by gcongr
      _ = 1 / 2 ^ 11 := by field_simp
  have hqr1 : q * r ≤ 1 / 2 ^ 12 := by
    have : q * r * 2 ≤ q * (r : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr0 (mul_nonneg hq0 hrp.le)
      calc _ ≤ q * r * r := this
        _ = _ := by ring
    linarith
  have hq1 : q ≤ 1 / 2 ^ 13 := by
    have := mul_le_mul_of_nonneg_left hr0 hq0
    linarith
  set κ : ℝ := 1 / (16 * r) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκr : κ * r = 1 / 16 := by rw [hκdef]; field_simp
  have hκ1 : κ ≤ 1 / 8 := by nlinarith
  have hεle : ε ≤ 1 / 2 ^ 20 := by
    have : ε * r = q ^ 2 := by rw [hq, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  -- pairwise near-invariance
  have hpair : ∀ i j, i ≠ j → ∑ y, ∑ y', pushLaw (Z j) R y * pushLaw (Z j) R y' *
      shiftD (pushLaw (Z i) R) (y + y') ≤ 8 * q := by
    intro i j hij
    obtain ⟨k, hk'⟩ : ∃ k : Fin (r + 1), k ∉ ({i, j} : Finset (Fin (r + 1))) := by
      by_contra hcon
      push Not at hcon
      have : (univ : Finset (Fin (r + 1))) ⊆ {i, j} := fun x _ => hcon x
      have := (Finset.card_le_card this).trans (Finset.card_le_two)
      simp at this; omega
    simp only [mem_insert, mem_singleton, not_or] at hk'
    let E : Finset (Fin (r + 1)) := univ.filter fun l => l ≠ i ∧ l ≠ j ∧ l ≠ k
    have t1 := triple_corr hR Z h0 hij (Ne.symm hk'.1) (Ne.symm hk'.2) E (fun l => by simp [E])
    have t2 := triple_corr hR Z h0 (Ne.symm hk'.2 : j ≠ k).symm hk'.1 hij.symm E
      (fun l => by simp only [E, mem_filter, mem_univ, true_and]; tauto)
    refine triple_shift bin_add_self hR (Z k) (Z j) (fun ω => ∑ l ∈ E, Z l ω) (Z i) ?_
      (t1.trans (hk i)) (t2.trans (hk k))
    intro ω hω
    have hs := h0 ω hω
    rw [sum_split3 hij (Ne.symm hk'.1) (Ne.symm hk'.2) E (fun l => by simp [E])
      (fun l => Z l ω)] at hs
    calc Z i ω = Z i ω + (Z i ω + (Z j ω + (Z k ω + ∑ l ∈ E, Z l ω))) := by rw [hs, add_zero]
      _ = (Z i ω + Z i ω) + (Z k ω + Z j ω + ∑ l ∈ E, Z l ω) := by abel
      _ = _ := by rw [bin_add_self, zero_add]
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨H, hH⟩ := subgroup_close (fun i => pushLaw_isLaw (Z i) hR) hκ0 hκ1
    (by nlinarith : 4 * (8 * q) < κ) hpair
  choose x0 hx0 using hH
  -- the first `r` coordinates
  let V : Ω → Fin r → G := fun ω l => Z l.castSucc ω
  let ext : (Fin r → G) → Fin (r + 1) → G := fun v => Fin.snoc (α := fun _ => G) v (∑ l, v l)
  have hext : ∀ ω, R ω ≠ 0 → U ω = ext (V ω) := by
    intro ω hω
    funext l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [ext, Fin.snoc_last, U, V]
      have hs := h0 ω hω
      rw [Fin.sum_univ_castSucc] at hs
      calc Z (Fin.last r) ω = (∑ l : Fin r, Z l.castSucc ω + Z (Fin.last r) ω) +
            Z (Fin.last r) ω := by rw [hs, zero_add]
        _ = _ := by rw [add_assoc, bin_add_self, add_zero]
    · simp only [ext, Fin.snoc_castSucc, U, V]
  have hVU : Hr R V = Hr R U :=
    Hr_eq_of_det hR U V (fun u l => u l.castSucc) ext (fun _ _ => rfl) hext
  let f' : (Fin r → G) → Fin (2 ^ n) := fun v => f (ext v)
  have hF : Hr R (fun ω => f (U ω)) = Hr R (fun ω => f' (V ω)) :=
    Hr_congr fun ω hω => by simp only [f']; rw [← hext ω hω]
  rw [hF] at h2 h3
  have hRV := pushLaw_isLaw V hR
  -- closeness to the product of cosets
  let T : Fin r → Set G := fun l => {x | x + x0 l.castSucc ∈ H}
  let K : Set (Fin r → G) := Set.univ.pi T
  have hTcard : ∀ l, (T l).ncard = 2 ^ finrank (ZMod 2) H := by
    intro l
    have : T l = (Equiv.addRight (x0 l.castSucc)) ⁻¹' (H : Set G) := rfl
    rw [this, Set.ncard_preimage_of_injective_subset_range (Equiv.injective _) (by
      rw [(Equiv.addRight (x0 l.castSucc)).surjective.range_eq]; exact Set.subset_univ _)]
    exact grp_ncard_submodule H
  have hTne : ∀ l, (T l).Nonempty := fun l => by
    rw [← Set.ncard_pos (Set.toFinite _), hTcard]; positivity
  have hKne : K.Nonempty := Set.univ_pi_nonempty_iff.2 hTne
  have hKcard : K.ncard = 2 ^ (r * finrank (ZMod 2) H) := by
    have : K = ((Fintype.piFinset fun l => (T l).toFinset : Finset (Fin r → G)) : Set _) := by
      ext v; simp [K]
    rw [this, Set.ncard_coe_finset, Fintype.card_piFinset]
    have : ∀ l, (T l).toFinset.card = 2 ^ finrank (ZMod 2) H := fun l => by
      rw [← Set.ncard_eq_toFinset_card', hTcard]
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  have hKunif : (fun v : Fin r → G => ∏ l, unifOn (T l) (v l)) = unifOn K := by
    funext v
    unfold unifOn
    by_cases hv : v ∈ K
    · rw [ite_eq_left hv, hKcard, Finset.prod_congr rfl fun l _ =>
        ite_eq_left (show v l ∈ T l from hv l (Set.mem_univ l))]
      simp only [hTcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      rw [inv_pow, ← pow_mul, mul_comm]
    · rw [ite_eq_right hv]
      simp only [K, Set.mem_univ_pi, not_forall] at hv
      obtain ⟨l, hl⟩ := hv
      exact Finset.prod_eq_zero (mem_univ l) (ite_eq_right hl)
  have hclose : l1 (pushLaw V R) (unifOn K) ≤ 1 / 4 := by
    have c1 : l1 (pushLaw V R) (fun v => ∏ l, pushLaw (Z (Fin.castSucc l)) R (v l)) ≤ 2 * q := by
      refine l1_le_of_kl hRV (prod_pushLaw_isLaw fun l => pushLaw_isLaw _ hR)
        (pi_absCont hR fun l : Fin r => Z l.castSucc) ?_
      have := Hr_pi_eq hR (fun l : Fin r => Z l.castSucc)
      have e : S = ∑ l : Fin r, Hr R (Z l.castSucc) + Hr R (Z (Fin.last r)) := by
        rw [hS, Fin.sum_univ_castSucc]
      have := hk (Fin.last r)
      change finiteKL (pushLaw (fun ω (i : Fin r) => Z i.castSucc ω) R) _ ≤ _
      have hVU' : Hr R (fun ω (i : Fin r) => Z i.castSucc ω) = Hr R U := hVU
      linarith
    have c2 := l1_prod_le r (fun l => pushLaw (Z (Fin.castSucc l)) R) (fun l => unifOn (T l))
      (fun l => pushLaw_isLaw _ hR) (fun l => unifOn_isLaw (hTne l))
    rw [hKunif] at c2
    have c3 : ∑ l : Fin r, l1 (pushLaw (Z (Fin.castSucc l)) R) (unifOn (T l)) ≤
        ∑ _l : Fin r, (2 * κ + 4 * (8 * q)) := Finset.sum_le_sum fun l _ => hx0 l.castSucc
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at c3
    have c4 := l1_triangle (pushLaw V R)
      (fun v => ∏ l, pushLaw (Z (Fin.castSucc l)) R (v l)) (unifOn K)
    nlinarith
  have hne : r * finrank (ZMod 2) H ≠ n := fun h => hdiv ⟨_, h.symm⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- the product of cosets is too small to feed the labels
    let D : Finset (Fin r → G) := univ.filter fun v => v ∈ K
    have hDc : D.card = 2 ^ (r * finrank (ZMod 2) H) := by
      rw [← hKcard]; exact grp_card_filter_mem K
    have hDK : ∑ v ∈ D, unifOn K v = 1 := by
      rw [← (unifOn_isLaw hKne).sum_one]
      refine Finset.sum_subset (subset_univ _) fun v _ hv => ?_
      unfold unifOn
      exact ite_eq_right fun h => hv (by simp [D, h])
    have d1 := (abs_le.1 (abs_event_sub_le (pushLaw V R) (unifOn K) D)).1
    let lam := pushLaw f' (pushLaw V R)
    have hlam : IsLaw lam := pushLaw_isLaw _ hRV
    let un : Fin (2 ^ n) → ℝ := unifOn Set.univ
    have hun : IsLaw un := unifOn_isLaw ⟨⟨0, by positivity⟩, trivial⟩
    have hunv : ∀ b, un b = ((2 : ℝ) ^ n)⁻¹ := fun b => by
      simp only [un]; unfold unifOn
      rw [ite_eq_left (Set.mem_univ b), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      push_cast; rfl
    have hkl : finiteKL lam un ≤ ε := by
      have := finiteKL_add_entropy (P := un) hlam.nonneg fun x _ => by rw [hunv]; positivity
      simp only [hunv, ← Finset.sum_mul, hlam.sum_one, one_mul, Real.log_inv, neg_neg,
        Real.log_pow] at this
      rw [mul_div_assoc, div_self log_two_pos'.ne', mul_one] at this
      have e : entropyBits lam = Hr R (fun ω => f' (V ω)) := by
        simp only [lam]; rw [ent_pushLaw_comp]; rfl
      linarith
    have d2 := l1_le_of_kl hlam hun (fun x _ => by rw [hunv]; positivity) hkl
    have d3 := (abs_le.1 (abs_event_sub_le lam un (D.image f'))).2
    have d4 : ∑ v ∈ D, pushLaw V R v ≤ ∑ b ∈ D.image f', lam b := by
      simp only [lam]
      have e : ∑ b ∈ D.image f', pushLaw f' (pushLaw V R) b =
          ∑ b, pushLaw f' (pushLaw V R) b * (if b ∈ D.image f' then 1 else 0) := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rw [e, sum_pushLaw_mul f' (pushLaw V R) (fun b => if b ∈ D.image f' then (1 : ℝ) else 0)]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ D) fun v _ _ => ?_)
      · refine Finset.sum_le_sum fun v hv => ?_
        rw [ite_eq_left (mem_image_of_mem f' hv), mul_one]
      · exact mul_nonneg (hRV.nonneg v) (by split_ifs <;> norm_num)
    have d5 : ∑ b ∈ D.image f', un b ≤ 1 / 2 := by
      simp only [hunv, Finset.sum_const, nsmul_eq_mul]
      have : ((D.image f').card : ℝ) ≤ 2 ^ (r * finrank (ZMod 2) H) := by
        exact_mod_cast (Finset.card_image_le).trans hDc.le
      have h4 : (2 : ℝ) ^ (r * finrank (ZMod 2) H) * 2 ≤ 2 ^ n := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hlt
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have d6 : √ε ≤ 1 / 2 ^ 10 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num at hεle ⊢; exact hεle⟩
    rw [hDK] at d1
    linarith
  · -- the product of cosets is too large to decode from the labels
    obtain ⟨D, hD, hDm⟩ := decode hRV f'
    have e1 : entropyBits (pushLaw V R) = Hr R U := hVU
    have e2 : entropyBits (pushLaw f' (pushLaw V R)) = Hr R (fun ω => f' (V ω)) := by
      rw [ent_pushLaw_comp]; rfl
    rw [e1, e2] at hDm
    have d1 := (abs_le.1 (abs_event_sub_le (pushLaw V R) (unifOn K) D)).2
    have d2 := sum_unifOn_le K D
    have d3 : (D.card : ℝ) / K.ncard ≤ 1 / 2 := by
      rw [hKcard, div_le_iff₀ (by positivity)]
      have h5 : (D.card : ℝ) ≤ 2 ^ n := by
        rw [Fintype.card_fin] at hD; exact_mod_cast hD
      have h4 : (2 : ℝ) ^ n * 2 ≤ 2 ^ (r * finrank (ZMod 2) H) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hgt
      push_cast
      linarith
    linarith

end Main

end AffineMemory
