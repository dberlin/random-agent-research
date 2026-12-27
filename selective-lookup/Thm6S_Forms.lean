module

public import Thm6S_Gowers

/-!
# Theorem 6, products: multilinear forms over `F₂` and the first count

* `Vec d = F₂^d`, `Form d k` = functions of `k` vectors, `IsML` = additive in
  every slot.
* `card_mlSet`: there are at most `2^(d^k)` multilinear `k`-forms.
* `bias w A`: mean sign of `A` at independent inputs drawn uniformly from a
  family `w : ι → F₂^d`; `FS w γ`: all nontrivial Fourier coefficients of the
  law of `w` are at most `γ`.
* `mass_le`: a subspace `U` has mass at most `2^(dim U - d) + γ`.
* `count1`: for `k ≥ 2` the number of multilinear `k`-forms of bias at least
  `2^-r` is at most `2^(K_k (r+1) (d+1)^(k-1))` when `γ ≤ 2^-(r+k)`
  (paper: "Two counts", first count; the second count is not needed in this
  route, see `Thm6S_Gowers.gcs`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset Matrix Module
open scoped Classical

noncomputable section

/-- Vectors of length `d` over `F₂`. -/
abbrev Vec (d : ℕ) := Fin d → ZMod 2

/-- Functions of `k` vectors. -/
abbrev Form (d k : ℕ) := (Fin k → Vec d) → ZMod 2

variable {d : ℕ}

/-- Multilinear (additive in every slot; over `F₂` this is linearity). -/
def IsML {k : ℕ} (A : Form d k) : Prop :=
  ∀ (h : Fin k → Vec d) (l : Fin k) (u v : Vec d),
    A (Function.update h l (u + v)) = A (Function.update h l u) + A (Function.update h l v)

/-- Contraction in the first slot. -/
def contr {k : ℕ} (A : Form d (k + 1)) (v : Vec d) : Form d k := fun r => A (Fin.cons v r)

theorem IsML.contr {k : ℕ} {A : Form d (k + 1)} (hA : IsML A) (v : Vec d) :
    IsML (Thm6S.contr A v) := by
  intro r l u w
  simp only [Thm6S.contr, Fin.cons_update]
  exact hA _ _ u w

/-- The first slot as a linear map. -/
def slot0 {k : ℕ} {A : Form d (k + 1)} (hA : IsML A) (r : Fin k → Vec d) :
    Vec d →ₗ[ZMod 2] ZMod 2 :=
  (AddMonoidHom.mk' (fun v => A (Fin.cons v r)) fun u w => by
    have := hA (Fin.cons 0 r) 0 u w
    simpa only [Fin.update_cons_zero] using this).toZModLinearMap 2

theorem slot0_apply {k : ℕ} {A : Form d (k + 1)} (hA : IsML A) (r : Fin k → Vec d) (v : Vec d) :
    slot0 hA r v = A (Fin.cons v r) := rfl

theorem IsML.cons_sum {k : ℕ} {A : Form d (k + 1)} (hA : IsML A) {ι : Type*} (s : Finset ι)
    (t : ι → ZMod 2) (g : ι → Vec d) (r : Fin k → Vec d) :
    A (Fin.cons (∑ i ∈ s, t i • g i) r) = ∑ i ∈ s, t i * A (Fin.cons (g i) r) := by
  rw [← slot0_apply hA, map_sum]
  simp only [map_smul, smul_eq_mul, slot0_apply]

theorem IsML.cons_expand {k : ℕ} {A : Form d (k + 1)} (hA : IsML A) (v : Vec d)
    (r : Fin k → Vec d) :
    A (Fin.cons v r) = ∑ a, v a * A (Fin.cons (Pi.single a 1) r) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  exact hA.cons_sum univ _ _ r

/-! ### Counting multilinear forms -/

/-- The multilinear `k`-forms. -/
def mlSet (d k : ℕ) : Finset (Form d k) := univ.filter fun A => IsML A

theorem card_mlSet (d k : ℕ) : (mlSet d k).card ≤ 2 ^ (d ^ k) := by
  induction k with
  | zero =>
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_unique]
    simp
  | succ k ih =>
    have hinj : Set.InjOn (fun A : Form d (k + 1) => fun a : Fin d => contr A (Pi.single a 1))
        (mlSet d (k + 1) : Set (Form d (k + 1))) := by
      intro A hA A' hA' heq
      have hA1 : IsML A := (mem_filter.mp hA).2
      have hA1' : IsML A' := (mem_filter.mp hA').2
      funext h
      rw [← Fin.cons_self_tail h, hA1.cons_expand, hA1'.cons_expand]
      refine sum_congr rfl fun a _ => ?_
      have := congrFun (congrFun heq a) (Fin.tail h)
      simp only [contr] at this
      rw [this]
    calc (mlSet d (k + 1)).card ≤ (Fintype.piFinset fun _ : Fin d => mlSet d k).card := by
          refine card_le_card_of_injOn _ ?_ hinj
          intro A hA
          refine Fintype.mem_piFinset.mpr fun a => ?_
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hA)).2.contr _⟩
      _ = (mlSet d k).card ^ d := by
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ ≤ (2 ^ d ^ k) ^ d := Nat.pow_le_pow_left ih d
      _ = 2 ^ d ^ (k + 1) := by rw [← pow_mul, pow_succ]

/-! ### Bias and Fourier coefficients -/

/-- Mean sign of `A` at independent inputs uniform on the family `w`. -/
def bias {ι : Type*} [Fintype ι] {k : ℕ} (w : ι → Vec d) (A : Form d k) : ℝ :=
  avg fun i : Fin k → ι => sgn (A fun j => w (i j))

theorem bias_succ {ι : Type*} [Fintype ι] {k : ℕ} (w : ι → Vec d) (A : Form d (k + 1)) :
    bias w A = avg fun i₀ : ι => bias w (contr A (w i₀)) := by
  unfold bias
  rw [avg_pi_succ]
  refine avg_congr fun i₀ => avg_congr fun i => ?_
  simp only [contr]
  congr 2
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem abs_bias_le_one {ι : Type*} [Fintype ι] {k : ℕ} (w : ι → Vec d) (A : Form d k) :
    |bias w A| ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin k → ι) with h | h
  · unfold bias avg; simp
  refine (abs_avg_le _).trans ?_
  calc (avg fun i : Fin k → ι => |sgn (A fun j => w (i j))|) = avg fun _ : Fin k → ι => (1 : ℝ) :=
        avg_congr fun i => abs_sgn _
    _ = 1 := avg_const 1
    _ ≤ 1 := le_rfl

/-- All nontrivial Fourier coefficients of the law of `w` are at most `γ`. -/
def FS {ι : Type*} [Fintype ι] (w : ι → Vec d) (γ : ℝ) : Prop :=
  ∀ c : Vec d, c ≠ 0 → |avg fun i => sgn (c ⬝ᵥ w i)| ≤ γ

/-- The uniform law has no nontrivial Fourier coefficient. -/
theorem fs_uniform (d : ℕ) : FS (fun v : Vec d => v) 0 := by
  intro c hc
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have ha1 : c a = 1 := (zmod2_cases (c a)).resolve_left ha
  set e : Vec d := Pi.single a 1 with he
  have h1 : (∑ v : Vec d, sgn (c ⬝ᵥ (v + e))) = ∑ v : Vec d, sgn (c ⬝ᵥ v) :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ (fun v => by simp only [Equiv.coe_addRight])
  have h2 : ∀ v : Vec d, sgn (c ⬝ᵥ (v + e)) = -sgn (c ⬝ᵥ v) := by
    intro v
    rw [dotProduct_add, he, dotProduct_single, ha1, mul_one, sgn_add, sgn_one, mul_neg_one]
  simp only [h2, sum_neg_distrib] at h1
  have hsum : (∑ v : Vec d, sgn (c ⬝ᵥ v)) = 0 := by linarith
  unfold avg
  rw [hsum, zero_div, abs_zero]

/-! ### The mass of a subspace -/

/-- `c ↦ (u ↦ c · u)` on `U`. -/
def psiMap (U : Submodule (ZMod 2) (Vec d)) : Vec d →ₗ[ZMod 2] (U →ₗ[ZMod 2] ZMod 2) :=
  (dotProductBilin (ZMod 2) (ZMod 2)).compl₂ U.subtype

/-- The orthogonal complement for the dot product. -/
def orth (U : Submodule (ZMod 2) (Vec d)) : Submodule (ZMod 2) (Vec d) :=
  LinearMap.ker (psiMap U)

theorem mem_orth (U : Submodule (ZMod 2) (Vec d)) (c : Vec d) :
    c ∈ orth U ↔ ∀ u ∈ U, c ⬝ᵥ u = 0 := by
  simp [orth, psiMap, LinearMap.ext_iff]

theorem finrank_orth (U : Submodule (ZMod 2) (Vec d)) :
    d ≤ finrank (ZMod 2) (orth U) + finrank (ZMod 2) U := by
  have h := LinearMap.finrank_range_add_finrank_ker (psiMap U)
  rw [Module.finrank_fin_fun] at h
  have hr : finrank (ZMod 2) (LinearMap.range (psiMap U)) ≤ finrank (ZMod 2) U := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    exact Subspace.dual_finrank_eq
  have e : orth U = LinearMap.ker (psiMap U) := rfl
  rw [e]
  omega

/-- The orthogonal complement as a finset. -/
def orthF (U : Submodule (ZMod 2) (Vec d)) : Finset (Vec d) := univ.filter fun c => c ∈ orth U

theorem card_orthF (U : Submodule (ZMod 2) (Vec d)) :
    (2 : ℝ) ^ d ≤ (orthF U).card * 2 ^ finrank (ZMod 2) U := by
  have hc : (orthF U).card = 2 ^ finrank (ZMod 2) (orth U) := by
    unfold orthF
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := orth U), ZMod.card]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (finrank_orth U)

theorem char_sum_orth (U : Submodule (ZMod 2) (Vec d)) (v : Vec d) :
    0 ≤ ∑ c ∈ orthF U, sgn (c ⬝ᵥ v) ∧
      (v ∈ U → ∑ c ∈ orthF U, sgn (c ⬝ᵥ v) = (orthF U).card) := by
  have hall : (∀ c ∈ orthF U, c ⬝ᵥ v = 0) → ∑ c ∈ orthF U, sgn (c ⬝ᵥ v) = (orthF U).card := by
    intro h
    rw [sum_congr rfl fun c hc => by rw [h c hc, sgn_zero], sum_const, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun hv => hall fun c hc => (mem_orth U c).mp (mem_filter.mp hc).2 v hv⟩
  by_cases hex : ∃ c₀ ∈ orthF U, c₀ ⬝ᵥ v = 1
  · obtain ⟨c₀, hc₀, hc₀v⟩ := hex
    have hc₀' : c₀ ∈ orth U := (mem_filter.mp hc₀).2
    have hcc : c₀ + c₀ = 0 := funext fun a => CharTwo.add_self_eq_zero (c₀ a)
    have hflip : ∑ c ∈ orthF U, sgn (c ⬝ᵥ v) = -∑ c ∈ orthF U, sgn (c ⬝ᵥ v) := by
      rw [← sum_neg_distrib]
      refine sum_nbij' (fun c => c + c₀) (fun c => c + c₀) ?_ ?_ ?_ ?_ ?_
      · intro c hc
        exact mem_filter.mpr ⟨mem_univ _, (orth U).add_mem (mem_filter.mp hc).2 hc₀'⟩
      · intro c hc
        exact mem_filter.mpr ⟨mem_univ _, (orth U).add_mem (mem_filter.mp hc).2 hc₀'⟩
      · intro c _
        rw [add_assoc, hcc, add_zero]
      · intro c _
        rw [add_assoc, hcc, add_zero]
      · intro c _
        rw [add_dotProduct, hc₀v, sgn_add, sgn_one]
        ring
    linarith
  · push Not at hex
    rw [hall fun c hc => (zmod2_cases _).resolve_right (hex c hc)]
    exact Nat.cast_nonneg _

/-- **Mass of a subspace**: `Pr[w ∈ U] ≤ 2^(dim U) / 2^d + γ`. -/
theorem mass_le {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → Vec d) {γ : ℝ} (hw : FS w γ)
    (hγ : 0 ≤ γ) (U : Submodule (ZMod 2) (Vec d)) :
    avg (fun i => if w i ∈ U then (1 : ℝ) else 0) ≤ 2 ^ finrank (ZMod 2) U / 2 ^ d + γ := by
  set O := orthF U with hO
  have h0O : (0 : Vec d) ∈ O := mem_filter.mpr ⟨mem_univ _, (orth U).zero_mem⟩
  have hNpos : (0 : ℝ) < O.card := by exact_mod_cast card_pos.mpr ⟨0, h0O⟩
  have hind : ∀ i, (if w i ∈ U then (1 : ℝ) else 0) ≤ (∑ c ∈ O, sgn (c ⬝ᵥ w i)) / O.card := by
    intro i
    obtain ⟨hnn, hU⟩ := char_sum_orth U (w i)
    split_ifs with h
    · rw [hU h, div_self hNpos.ne']
    · exact div_nonneg hnn hNpos.le
  have hswap : (avg fun i => (∑ c ∈ O, sgn (c ⬝ᵥ w i)) / O.card) =
      (∑ c ∈ O, avg fun i => sgn (c ⬝ᵥ w i)) / O.card := by
    unfold avg
    rw [← sum_div, Finset.sum_comm, sum_div, sum_div, sum_div]
    refine sum_congr rfl fun c _ => ?_
    rw [div_div, div_div, mul_comm]
  have hterms : (∑ c ∈ O, avg fun i => sgn (c ⬝ᵥ w i)) ≤ 1 + (O.card - 1) * γ := by
    rw [← add_sum_erase O _ h0O]
    have h1 : (avg fun i => sgn ((0 : Vec d) ⬝ᵥ w i)) = 1 := by
      simp only [zero_dotProduct, sgn_zero]; exact avg_const 1
    rw [h1]
    have h2 : (∑ c ∈ O.erase 0, avg fun i => sgn (c ⬝ᵥ w i)) ≤ ∑ _c ∈ O.erase 0, γ :=
      sum_le_sum fun c hc => (le_abs_self _).trans (hw c (ne_of_mem_erase hc))
    rw [sum_const, card_erase_of_mem h0O, nsmul_eq_mul] at h2
    have : ((O.card - 1 : ℕ) : ℝ) = (O.card : ℝ) - 1 := by
      rw [Nat.cast_sub (card_pos.mpr ⟨0, h0O⟩), Nat.cast_one]
    rw [this] at h2
    linarith
  have hfin := card_orthF U
  calc avg (fun i => if w i ∈ U then (1 : ℝ) else 0)
      ≤ avg fun i => (∑ c ∈ O, sgn (c ⬝ᵥ w i)) / O.card := avg_le_avg hind
    _ = (∑ c ∈ O, avg fun i => sgn (c ⬝ᵥ w i)) / O.card := hswap
    _ ≤ (1 + (O.card - 1) * γ) / O.card := div_le_div_of_nonneg_right hterms hNpos.le
    _ ≤ 1 / O.card + γ := by
        rw [div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
        nlinarith
    _ ≤ 2 ^ finrank (ZMod 2) U / 2 ^ d + γ := by
        have : 1 / (O.card : ℝ) ≤ 2 ^ finrank (ZMod 2) U / 2 ^ d := by
          rw [div_le_div_iff₀ hNpos (by positivity)]
          linarith
        linarith

/-! ### One-forms -/

/-- The coefficient vector of a one-form. -/
def coef1 (B : Form d 1) : Vec d := fun a => B (Fin.cons (Pi.single a 1) Fin.elim0)

theorem IsML.eval1 {B : Form d 1} (hB : IsML B) (r : Fin 1 → Vec d) : B r = coef1 B ⬝ᵥ r 0 := by
  have hr : r = Fin.cons (r 0) Fin.elim0 := by
    funext j; refine Fin.cases rfl (fun j => j.elim0) j
  rw [hr, hB.cons_expand]
  unfold dotProduct coef1
  refine sum_congr rfl fun a _ => ?_
  simp only [Fin.cons_zero]
  ring

theorem bias_one {ι : Type*} [Fintype ι] (w : ι → Vec d) {B : Form d 1} (hB : IsML B) :
    bias w B = avg fun i => sgn (coef1 B ⬝ᵥ w i) := by
  rw [bias_succ]
  refine avg_congr fun i => ?_
  unfold bias
  rw [avg_pi_zero]
  simp only [contr]
  rw [hB.eval1]
  simp

/-! ### The first count -/

/-- Forms of bias at least `θ`. -/
def badSet {ι : Type*} [Fintype ι] (k : ℕ) (w : ι → Vec d) (θ : ℝ) : Finset (Form d k) :=
  univ.filter fun A => IsML A ∧ θ ≤ |bias w A|

/-- The constants of the first count. -/
def KK : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 * KK k + 3

/-- The two-slot decoder: `∑_{t<n} (B_t · h₀) (U_t · h₁)`. -/
def decode2 (n : ℕ) (p : (Fin n → Vec d) × (Fin n → Vec d)) : Form d 2 :=
  fun h => ∑ t, (p.1 t ⬝ᵥ h 0) * (p.2 t ⬝ᵥ h 1)

theorem count1_two {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → Vec d) (γ : ℝ) (r : ℕ)
    (hw : FS w γ) (hγ : 0 ≤ γ) (hγr : γ * 2 ^ (r + 2) ≤ 1) :
    (badSet 2 w (1 / 2 ^ r)).card ≤ 2 ^ (KK 0 * (r + 1) * (d + 1) ^ 1) := by
  -- every bad form has a factorization of length at most `r + 1`
  have key : ∀ A ∈ badSet 2 w (1 / 2 ^ r), ∃ n ∈ range (r + 2),
      A ∈ (univ : Finset ((Fin n → Vec d) × (Fin n → Vec d))).image (decode2 n) := by
    intro A hA
    obtain ⟨hML, hbias⟩ := (mem_filter.mp hA).2
    let aL : Vec d →ₗ[ZMod 2] Vec d :=
      LinearMap.pi fun b => slot0 hML (Fin.cons (Pi.single b 1) Fin.elim0)
    have haL : ∀ v, aL v = coef1 (contr A v) := fun v => rfl
    -- bias is controlled by the kernel
    have hb1 : |bias w A| ≤ avg (fun i => if w i ∈ LinearMap.ker aL then (1 : ℝ) else 0) + γ := by
      rw [bias_succ]
      refine (abs_avg_le _).trans ?_
      rw [← avg_const (α := ι) γ, ← avg_add]
      refine avg_le_avg fun i => ?_
      rw [bias_one w (hML.contr _)]
      by_cases hk : w i ∈ LinearMap.ker aL
      · simp only [hk, ↓reduceIte]
        have := abs_avg_le (fun j => sgn (coef1 (contr A (w i)) ⬝ᵥ w j))
        have h1 : (avg fun j => |sgn (coef1 (contr A (w i)) ⬝ᵥ w j)|) = 1 := by
          simp only [abs_sgn]; exact avg_const 1
        linarith
      · simp only [hk, ↓reduceIte, zero_add]
        refine hw _ ?_
        rw [← haL]
        exact hk
    have hm := mass_le w hw hγ (LinearMap.ker aL)
    set f := finrank (ZMod 2) (LinearMap.ker aL) with hf
    have hdf : d ≤ f + (r + 1) := by
      have h2 : (1 : ℝ) / 2 ^ (r + 1) ≤ 2 ^ f / 2 ^ d := by
        have : (1 : ℝ) / 2 ^ r - 2 * γ ≥ 1 / 2 ^ (r + 1) := by
          have h4 : (2 : ℝ) * γ ≤ 1 / 2 ^ (r + 1) := by
            rw [le_div_iff₀ (by positivity)]
            calc 2 * γ * 2 ^ (r + 1) = γ * 2 ^ (r + 2) := by ring
              _ ≤ 1 := hγr
          rw [pow_succ] at h4 ⊢
          have : (1 : ℝ) / 2 ^ r = 2 * (1 / (2 ^ r * 2)) := by field_simp
          linarith
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add] at h2
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
    have hrank := LinearMap.finrank_range_add_finrank_ker aL
    rw [Module.finrank_fin_fun] at hrank
    set n := finrank (ZMod 2) (LinearMap.range aL) with hn
    refine ⟨n, mem_range.mpr (by omega), ?_⟩
    let bR : Basis (Fin n) (ZMod 2) (LinearMap.range aL) := Module.finBasis (ZMod 2) _
    let β : Fin n → Vec d →ₗ[ZMod 2] ZMod 2 := fun t => (bR.coord t).comp aL.rangeRestrict
    refine mem_image.mpr ⟨(fun t => (dotProductEquiv (ZMod 2) (Fin d)).symm (β t),
      fun t => (bR t : Vec d)), mem_univ _, ?_⟩
    funext h
    have hh : h = Fin.cons (h 0) (Fin.cons (h 1) Fin.elim0) := by
      funext j
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => j.elim0) j) j
    have hA2 : A h = aL (h 0) ⬝ᵥ h 1 := by
      conv_lhs => rw [hh]
      rw [haL]
      have := (hML.contr (h 0)).eval1 (Fin.cons (h 1) Fin.elim0)
      simp only [contr] at this ⊢
      rw [this]
      rfl
    rw [hA2]
    have hrepr : aL (h 0) = ∑ t, β t (h 0) • (bR t : Vec d) := by
      have := bR.sum_repr (aL.rangeRestrict (h 0))
      have h' := congrArg Subtype.val this
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
      rw [show aL (h 0) = ((aL.rangeRestrict (h 0) : LinearMap.range aL) : Vec d) from rfl, ← h']
      rfl
    rw [hrepr, sum_dotProduct]
    unfold decode2
    refine sum_congr rfl fun t _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    congr 1
    have := LinearEquiv.apply_symm_apply (dotProductEquiv (ZMod 2) (Fin d)) (β t)
    have h3 := LinearMap.congr_fun this (h 0)
    rw [← h3]
    rfl
  calc (badSet 2 w (1 / 2 ^ r)).card
      ≤ ((range (r + 2)).biUnion fun n =>
          (univ : Finset ((Fin n → Vec d) × (Fin n → Vec d))).image (decode2 n)).card := by
        refine card_le_card fun A hA => ?_
        obtain ⟨n, hn, hA'⟩ := key A hA
        exact mem_biUnion.mpr ⟨n, hn, hA'⟩
    _ ≤ ∑ n ∈ range (r + 2), ((univ : Finset ((Fin n → Vec d) × (Fin n → Vec d))).image
          (decode2 n)).card := card_biUnion_le
    _ ≤ ∑ _n ∈ range (r + 2), 2 ^ (2 * (r + 1) * d) := by
        refine sum_le_sum fun n hn => card_image_le.trans ?_
        rw [card_univ, Fintype.card_prod]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rw [← pow_mul, ← pow_add]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := mem_range.mp hn
        nlinarith
    _ = (r + 2) * 2 ^ (2 * (r + 1) * d) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 2 ^ (r + 1) * 2 ^ (2 * (r + 1) * d) := by
        refine Nat.mul_le_mul_right _ ?_
        have := Nat.lt_two_pow_self (n := r + 1)
        omega
    _ ≤ 2 ^ (KK 0 * (r + 1) * (d + 1) ^ 1) := by
        rw [← pow_add]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        simp only [KK, pow_one]
        nlinarith

/-- The decoder in a basis `s`: `A h = ∑_{v ∈ s} (coordinate of h₀ at v) F_v (tail h)`. -/
def decodeS {k : ℕ} (s : Finset (Vec d)) (F : Vec d → Form d k) : Form d (k + 1) := fun h =>
  if hb : LinearIndepOn (ZMod 2) id (s : Set (Vec d)) ∧
      (⊤ : Submodule (ZMod 2) (Vec d)) ≤ Submodule.span (ZMod 2) (s : Set (Vec d)) then
    ∑ v : (s : Set (Vec d)),
      ((Basis.mk (v := fun x : (s : Set (Vec d)) => (x : Vec d)) hb.1
        (by simpa only [Subtype.range_coe] using hb.2)).repr (h 0) v) * F v (Fin.tail h)
  else 0

theorem decodeS_eq {k : ℕ} {A : Form d (k + 1)} (hA : IsML A) (s : Finset (Vec d))
    (hli : LinearIndepOn (ZMod 2) id (s : Set (Vec d)))
    (hsp : (⊤ : Submodule (ZMod 2) (Vec d)) ≤ Submodule.span (ZMod 2) (s : Set (Vec d)))
    (F : Vec d → Form d k) (hF : ∀ v ∈ s, F v = contr A v) : decodeS s F = A := by
  funext h
  unfold decodeS
  simp only [hli, hsp, and_self, ↓reduceDIte]
  set bs := Basis.mk (v := fun x : (s : Set (Vec d)) => (x : Vec d)) hli
    (by simpa only [Subtype.range_coe] using hsp)
  have hsum := bs.sum_repr (h 0)
  conv_rhs => rw [← Fin.cons_self_tail h, ← hsum]
  rw [hA.cons_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [hF v (mem_coe.mp v.2)]
  simp only [bs, contr]
  have hv := Basis.mk_apply (v := fun x : (s : Set (Vec d)) => (x : Vec d)) hli
    (by simpa only [Subtype.range_coe] using hsp) v
  rw [hv]

theorem count1_succ (k : ℕ)
    (ih : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → Vec d) (γ : ℝ) (r : ℕ),
      FS w γ → 0 ≤ γ → γ * 2 ^ (r + (k + 2)) ≤ 1 →
      (badSet (k + 2) w (1 / 2 ^ r)).card ≤ 2 ^ (KK k * (r + 1) * (d + 1) ^ (k + 1)))
    {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → Vec d) (γ : ℝ) (r : ℕ)
    (hw : FS w γ) (hγ : 0 ≤ γ) (hγr : γ * 2 ^ (r + (k + 3)) ≤ 1) :
    (badSet (k + 3) w (1 / 2 ^ r)).card ≤ 2 ^ (KK (k + 1) * (r + 1) * (d + 1) ^ (k + 2)) := by
  set N := badSet (k + 2) w (1 / 2 ^ (r + 1)) with hN
  set Ms := mlSet d (k + 2) with hMs
  have hNc : N.card ≤ 2 ^ (KK k * (r + 1 + 1) * (d + 1) ^ (k + 1)) :=
    ih w γ (r + 1) hw hγ (by rw [show r + 1 + (k + 2) = r + (k + 3) by ring]; exact hγr)
  let cand : Finset (Vec d) → Finset (Vec d) → Finset (Vec d → Form d (k + 2)) := fun s t =>
    Fintype.piFinset fun v => if v ∈ t then N else if v ∈ s then Ms else {0}
  have key : ∀ A ∈ badSet (k + 3) w (1 / 2 ^ r), ∃ s ∈ powersetCard d (univ : Finset (Vec d)),
      ∃ t ∈ s.powerset.filter (fun t => s.card ≤ t.card + (r + 2)),
        A ∈ (cand s t).image (decodeS s) := by
    intro A hA
    obtain ⟨hML, hbias⟩ := (mem_filter.mp hA).2
    set G1 : Set (Vec d) := {v | 1 / 2 ^ (r + 1) ≤ |bias w (contr A v)|} with hG1
    set U := Submodule.span (ZMod 2) G1 with hU
    -- the mass of `G1`
    have hmass1 : 1 / 2 ^ (r + 1) ≤ avg fun i => if w i ∈ U then (1 : ℝ) else 0 := by
      have h1 : |bias w A| ≤ avg (fun i => if w i ∈ G1 then (1 : ℝ) else 0) + 1 / 2 ^ (r + 1) := by
        rw [bias_succ]
        refine (abs_avg_le _).trans ?_
        have hc : avg (fun i => (if w i ∈ G1 then (1 : ℝ) else 0) + 1 / 2 ^ (r + 1)) =
            avg (fun i => if w i ∈ G1 then (1 : ℝ) else 0) + 1 / 2 ^ (r + 1) := by
          rw [avg_add, avg_const]
        rw [← hc]
        refine avg_le_avg fun i => ?_
        by_cases hi : w i ∈ G1
        · simp only [hi, ↓reduceIte]
          have := abs_bias_le_one w (contr A (w i))
          have : (0 : ℝ) ≤ 1 / 2 ^ (r + 1) := by positivity
          linarith
        · simp only [hi, ↓reduceIte, zero_add]
          exact (not_le.mp hi).le
      have h2 : avg (fun i => if w i ∈ G1 then (1 : ℝ) else 0) ≤
          avg fun i => if w i ∈ U then (1 : ℝ) else 0 := by
        refine avg_le_avg fun i => ?_
        by_cases hi : w i ∈ G1
        · have hiU : w i ∈ U := Submodule.subset_span hi
          simp [hi, hiU]
        · simp only [hi, ↓reduceIte]
          split_ifs <;> norm_num
      have h3 : (1 : ℝ) / 2 ^ r = 2 * (1 / 2 ^ (r + 1)) := by rw [pow_succ]; field_simp
      linarith
    have hm := mass_le w hw hγ U
    set fU := finrank (ZMod 2) U with hfU
    have hdf : d ≤ fU + (r + 2) := by
      have hγ' : γ ≤ 1 / 2 ^ (r + 2) := by
        rw [le_div_iff₀ (by positivity)]
        calc γ * 2 ^ (r + 2) ≤ γ * 2 ^ (r + (k + 3)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hγ
          _ ≤ 1 := hγr
      have h2 : (1 : ℝ) / 2 ^ (r + 2) ≤ 2 ^ fU / 2 ^ d := by
        have : (1 : ℝ) / 2 ^ (r + 1) = 2 * (1 / 2 ^ (r + 2)) := by
          field_simp; ring
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add] at h2
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
    -- a basis adapted to `G1`
    obtain ⟨b, hbG, hbsp, hbli⟩ := exists_linearIndependent (ZMod 2) G1
    obtain ⟨b', -, hbb', hsp', hli'⟩ :=
      exists_linearIndepOn_id_extension (K := ZMod 2) (s := b) (t := Set.univ) hbli
        (Set.subset_univ _)
    have hsp'' : (⊤ : Submodule (ZMod 2) (Vec d)) ≤ Submodule.span (ZMod 2) b' := by
      intro x _; exact hsp' (Set.mem_univ x)
    set s := b'.toFinset with hs
    set t := b.toFinset with ht
    have hcs : s.card = d := by
      have := finrank_span_set_eq_card (R := ZMod 2) (s := b') hli'
      rw [show Submodule.span (ZMod 2) b' = ⊤ from top_le_iff.mp hsp'', finrank_top,
        Module.finrank_fin_fun] at this
      rw [hs, ← this]
    have hct : t.card = fU := by
      have := finrank_span_set_eq_card (R := ZMod 2) (s := b) hbli
      rw [hbsp] at this
      rw [ht, hfU, this]
    have hts : t ⊆ s := by
      intro x hx
      rw [hs, Set.mem_toFinset]
      rw [ht, Set.mem_toFinset] at hx
      exact hbb' hx
    refine ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hcs⟩, t,
      mem_filter.mpr ⟨mem_powerset.mpr hts, by omega⟩, ?_⟩
    refine mem_image.mpr ⟨fun v => if v ∈ s then contr A v else 0, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun v => ?_
      by_cases hvt : v ∈ t
      · have hvs : v ∈ s := hts hvt
        simp only [hvt, hvs, ↓reduceIte]
        have hvG : v ∈ G1 := hbG (by rw [ht, Set.mem_toFinset] at hvt; exact hvt)
        exact mem_filter.mpr ⟨mem_univ _, hML.contr v, hvG⟩
      · by_cases hvs : v ∈ s
        · simp only [hvt, hvs, ↓reduceIte]
          exact mem_filter.mpr ⟨mem_univ _, hML.contr v⟩
        · simp [hvt, hvs]
    · have hcoe : (s : Set (Vec d)) = b' := by rw [hs, Set.coe_toFinset]
      refine decodeS_eq hML s (by rw [hcoe]; exact hli') (by rw [hcoe]; exact hsp'') _ ?_
      intro v hv
      simp [hv]
  -- counting the codes
  have hpi : ∀ s t, t ⊆ s → (cand s t).card ≤ N.card ^ t.card * Ms.card ^ (s.card - t.card) := by
    intro s t hts
    simp only [cand, Fintype.card_piFinset]
    rw [← prod_filter_mul_prod_filter_not univ (fun v => v ∈ t)]
    have e1 : (∏ v ∈ univ.filter (fun v => v ∈ t),
        (if v ∈ t then N else if v ∈ s then Ms else {0}).card) = N.card ^ t.card := by
      rw [prod_congr rfl (g := fun _ => N.card) fun v hv => by
        simp only [(mem_filter.mp hv).2, ↓reduceIte], prod_const]
      congr 1
      rw [filter_mem_eq_inter, univ_inter]
    have e2 : (∏ v ∈ univ.filter (fun v => v ∉ t),
        (if v ∈ t then N else if v ∈ s then Ms else {0}).card) ≤ Ms.card ^ (s.card - t.card) := by
      rw [prod_congr rfl (g := fun v => (if v ∈ s then Ms else {0}).card) fun v hv => by
        simp only [(mem_filter.mp hv).2, ↓reduceIte]]
      rw [← prod_filter_mul_prod_filter_not _ (fun v => v ∈ s)]
      have e3 : (∏ v ∈ (univ.filter fun v => v ∉ t).filter (fun v => v ∈ s),
          (if v ∈ s then Ms else {0}).card) = Ms.card ^ (s.card - t.card) := by
        rw [prod_congr rfl (g := fun _ => Ms.card) fun v hv => by
          simp only [(mem_filter.mp hv).2, ↓reduceIte], prod_const]
        congr 1
        rw [← card_sdiff_of_subset hts]
        congr 1
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_sdiff]
        tauto
      have e4 : (∏ v ∈ (univ.filter fun v => v ∉ t).filter (fun v => v ∉ s),
          (if v ∈ s then Ms else {0}).card) = 1 := by
        rw [prod_congr rfl (g := fun _ => 1) fun v hv => by
          simp only [(mem_filter.mp hv).2, ↓reduceIte, card_singleton]]
        simp
      rw [e3, e4, mul_one]
    rw [e1]
    exact Nat.mul_le_mul_left _ e2
  have hMs1 : 1 ≤ Ms.card := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, fun h l u v => by simp⟩⟩
  calc (badSet (k + 3) w (1 / 2 ^ r)).card
      ≤ ((powersetCard d (univ : Finset (Vec d))).biUnion fun s =>
          (s.powerset.filter (fun t => s.card ≤ t.card + (r + 2))).biUnion fun t =>
            (cand s t).image (decodeS s)).card := by
        refine card_le_card fun A hA => ?_
        obtain ⟨s, hs, t, ht, hA'⟩ := key A hA
        exact mem_biUnion.mpr ⟨s, hs, mem_biUnion.mpr ⟨t, ht, hA'⟩⟩
    _ ≤ ∑ s ∈ powersetCard d (univ : Finset (Vec d)),
          ∑ t ∈ s.powerset.filter (fun t => s.card ≤ t.card + (r + 2)),
            (cand s t).card := by
        refine card_biUnion_le.trans (sum_le_sum fun s _ => card_biUnion_le.trans
          (sum_le_sum fun t _ => card_image_le))
    _ ≤ ∑ _s ∈ powersetCard d (univ : Finset (Vec d)),
          2 ^ d * ((max N.card 1) ^ d * Ms.card ^ (r + 2)) := by
        refine sum_le_sum fun s hs => ?_
        have hsd := (mem_powersetCard.mp hs).2
        calc (∑ t ∈ s.powerset.filter (fun t => s.card ≤ t.card + (r + 2)), (cand s t).card)
            ≤ ∑ _t ∈ s.powerset.filter (fun t => s.card ≤ t.card + (r + 2)),
                (max N.card 1) ^ d * Ms.card ^ (r + 2) := by
              refine sum_le_sum fun t ht => ?_
              have hts := mem_powerset.mp (mem_filter.mp ht).1
              have htc := (mem_filter.mp ht).2
              refine (hpi s t hts).trans (Nat.mul_le_mul ?_ ?_)
              · calc N.card ^ t.card ≤ (max N.card 1) ^ t.card :=
                      Nat.pow_le_pow_left (le_max_left _ _) _
                  _ ≤ (max N.card 1) ^ d := Nat.pow_le_pow_right
                      (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
                      (by have := card_le_card hts; omega)
              · exact Nat.pow_le_pow_right hMs1 (by omega)
          _ ≤ ∑ _t ∈ s.powerset, (max N.card 1) ^ d * Ms.card ^ (r + 2) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
          _ = 2 ^ d * ((max N.card 1) ^ d * Ms.card ^ (r + 2)) := by
              rw [sum_const, card_powerset, hsd, smul_eq_mul]
    _ ≤ (2 ^ d) ^ d * (2 ^ d * ((max N.card 1) ^ d * Ms.card ^ (r + 2))) := by
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        rw [card_powersetCard, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        exact Nat.choose_le_pow _ _
    _ ≤ 2 ^ (KK (k + 1) * (r + 1) * (d + 1) ^ (k + 2)) := by
        have hD : 1 ≤ d + 1 := by omega
        set P := (d + 1) ^ (k + 1) with hPdef
        have hP : d + 1 ≤ P := by
          calc d + 1 = (d + 1) ^ 1 := (pow_one _).symm
            _ ≤ P := Nat.pow_le_pow_right hD (by omega)
        have hQ : d ^ (k + 2) ≤ (d + 1) * P := by
          rw [hPdef, ← pow_succ']; exact Nat.pow_le_pow_left (by omega) _
        have hmax : max N.card 1 ≤ 2 ^ (KK k * (r + 2) * P) :=
          max_le (by simpa using hNc) Nat.one_le_two_pow
        have hMsle : Ms.card ≤ 2 ^ (d ^ (k + 2)) := card_mlSet d (k + 2)
        calc (2 ^ d) ^ d * (2 ^ d * ((max N.card 1) ^ d * Ms.card ^ (r + 2)))
            ≤ (2 ^ d) ^ d * (2 ^ d * ((2 ^ (KK k * (r + 2) * P)) ^ d *
                (2 ^ (d ^ (k + 2))) ^ (r + 2))) := by gcongr
          _ = 2 ^ (d * d + (d + (KK k * (r + 2) * P * d + d ^ (k + 2) * (r + 2)))) := by
              simp only [← pow_mul, ← pow_add]
          _ ≤ 2 ^ (KK (k + 1) * (r + 1) * (d + 1) ^ (k + 2)) := by
              refine Nat.pow_le_pow_right (by norm_num) ?_
              have e : (d + 1) ^ (k + 2) = (d + 1) * P := by rw [hPdef, ← pow_succ']
              rw [e]
              simp only [KK]
              have h1 : d * d + d ≤ (d + 1) * P := by nlinarith
              have h2 : KK k * (r + 2) * P * d ≤ 2 * KK k * (r + 1) * ((d + 1) * P) := by
                have : KK k * (r + 2) * P * d ≤ KK k * (2 * (r + 1)) * (P * (d + 1)) := by
                  calc KK k * (r + 2) * P * d = (KK k * (r + 2)) * (P * d) := by ring
                    _ ≤ (KK k * (2 * (r + 1))) * (P * (d + 1)) :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
                        (Nat.mul_le_mul_left _ (by omega))
                calc KK k * (r + 2) * P * d ≤ KK k * (2 * (r + 1)) * (P * (d + 1)) := this
                  _ = 2 * KK k * (r + 1) * ((d + 1) * P) := by ring
              have h3 : d ^ (k + 2) * (r + 2) ≤ 2 * (r + 1) * ((d + 1) * P) := by
                calc d ^ (k + 2) * (r + 2) ≤ ((d + 1) * P) * (2 * (r + 1)) :=
                      Nat.mul_le_mul hQ (by omega)
                  _ = 2 * (r + 1) * ((d + 1) * P) := by ring
              have h4 : (d + 1) * P ≤ (r + 1) * ((d + 1) * P) := Nat.le_mul_of_pos_left _ (by omega)
              nlinarith

/-- **The first count** (paper, "Two counts"): for `k + 2 ≥ 2` slots, at most
`2^(K (r+1) (d+1)^(k+1))` multilinear forms have bias at least `2^-r` under a
law with Fourier coefficients at most `γ ≤ 2^-(r+k+2)`. -/
theorem count1 (k : ℕ) : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → Vec d) (γ : ℝ) (r : ℕ),
    FS w γ → 0 ≤ γ → γ * 2 ^ (r + (k + 2)) ≤ 1 →
    (badSet (k + 2) w (1 / 2 ^ r)).card ≤ 2 ^ (KK k * (r + 1) * (d + 1) ^ (k + 1)) := by
  induction k with
  | zero =>
    intro ι _ _ w γ r hw hγ hγr
    exact count1_two w γ r hw hγ hγr
  | succ k ih =>
    intro ι _ _ w γ r hw hγ hγr
    exact count1_succ k (fun w γ r => ih w γ r) w γ r hw hγ hγr

end

end Thm6S

end SelectiveLookup
