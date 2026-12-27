module

public import Thm6S_Dir
public import Thm6S_Sample
public import Thm6S_Poly
public import Thm6S_Sum

/-!
# Theorem 6, products: the union bound

`Regime k' CR ck Bk b` collects the numerical facts used for one `b`
(they hold for all large `b`, see `Thm6S_Regime.lean`). Under it,
`sel_of_regime` constructs the choice `sel` of `SelExists`: a configuration is
a set `S` of address bits with a set `Γ` of address gates; for each one the
space `E` and the good rows are chosen first (`cfg_data`), then the choices
`sel` that fail for some configuration and table are counted.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset Matrix Module Thm6 NetL
open scoped Classical

noncomputable section

/-! ### Parameters -/

/-- `b^(-1/8)`. -/
def bet (b : ℕ) : ℝ := (b : ℝ) ^ (-(1 / 8 : ℝ))

/-- `2^(-b/100)`. -/
def gam (b : ℕ) : ℝ := (2 : ℝ) ^ (-((b : ℝ) / 100))

/-- `2 k b^(-1/8)`. -/
def eta (k' b : ℕ) : ℝ := 2 * (k' + 2 : ℕ) * bet b

/-- The lower bound `M / (32 b^0.05)` for the number of active entries. -/
def W0 (b : ℕ) : ℝ := (2 : ℝ) ^ b / (32 * (b : ℝ) ^ (0.05 : ℝ))

/-- The bias exponent `⌈c_k 2^k (d - x₀)⌉`. -/
def uOf (k' : ℕ) (ck : ℝ) (b d : ℕ) : ℕ := ⌈ck * 2 ^ (k' + 2) * ((d : ℝ) - x0 (k' + 2) b)⌉₊

/-- **The numerical facts for one `b`.** -/
structure Regime (k' : ℕ) (CR ck Bk : ℝ) (b : ℕ) : Prop where
  hb : 3 ≤ b
  hck : 0 ≤ ck
  hβ : 2 * bet b < 1
  hγ0 : 0 < gam b
  hγ1 : gam b < 1
  fine : ((2 : ℝ) ^ b) ^ (-(1 / 5 : ℝ)) ≤ gam b
  rem : ∀ p : ℕ, ((2 : ℝ) ^ b) ^ (0.55 : ℝ) < 2 * p →
    0 < p - Nat.log 2 b ∧ (2 : ℝ) ^ (p - Nat.log 2 b - 1) / 2 ^ p + bet b ≤ 2 * bet b
  hoef : ∀ p d nΛ : ℕ, ((2 : ℝ) ^ b) ^ (0.55 : ℝ) < 2 * p → d ≤ d1 (k' + 2) b →
    (nΛ : ℝ) ≤ ((2 : ℝ) ^ b) ^ 2 →
    (2 : ℝ) ^ d * nΛ * (2 * Real.exp (-(gam b ^ 2 * ((p - Nat.log 2 b : ℕ) : ℝ) / 2))) < 1
  hg : ∀ d ≤ d1 (k' + 2) b, (2 * ((KK k' * (d + 1) ^ (k' + 1) : ℕ) + 1) : ℝ) ≤ W0 b
  hR : ∀ d ≤ d1 (k' + 2) b, ∀ w : ℕ, W0 b ≤ w →
    gam b * 2 ^ ((2 * d.choose (k' + 2) / w + 1) + (k' + 2)) ≤ 1
  w32 : W0 b ≤ (2 : ℝ) ^ b / 32
  w8 : W0 b ≤ 8 * ((2 : ℝ) ^ b / (b : ℝ) ^ (0.05 : ℝ))
  heta : 0 < 4 * eta k' b ∧ 4 * eta k' b ≤ 1
  t1 : (b : ℝ) ^ capH b * Real.exp (CR * 2 ^ b / b) *
      ((b : ℝ) ^ (capH b / 2) * Real.exp (CR * 2 ^ b / b)) *
      (2 * (4 * eta k' b) ^ (W0 b / 4 - 1 / 2) * Real.exp (16 * eta k' b ^ 2 * 2 ^ b)) ≤ 1 / 4
  t2 : ∀ d m : ℕ, x0 (k' + 2) b + Bk * ell (k' + 2) b ≤ d → d ≤ d1 (k' + 2) b →
    (d < d1 (k' + 2) b → m ≤ 2 * d) → m ≤ capH b →
    (2 : ℝ) ^ b + KK k' * (uOf k' ck b d + 3) * (d + 1) ^ (k' + 1) + (3 * b + 1) * m + 5 + 3 * CR ≤
      d.choose (k' + 2)

/-! ### Small facts -/

theorem fs_mono {d : ℕ} {ι : Type*} [Fintype ι] {w : ι → Vec d} {γ γ' : ℝ} (hw : FS w γ)
    (h : γ ≤ γ') : FS w γ' := fun c hc => (hw c hc).trans h

theorem fs_univ {d : ℕ} {Λ : Type} [Fintype Λ] (lt : Λ → Vec d) {γ : ℝ} (hw : FS lt γ) :
    FS (nu lt (univ : Finset Λ)) γ := by
  intro c hc
  have := avg_equiv (Equiv.subtypeUnivEquiv (fun x : Λ => mem_univ x))
    (fun r => sgn (c ⬝ᵥ lt r))
  unfold nu
  rw [show (fun i : (univ : Finset Λ) => sgn (c ⬝ᵥ lt ↑i)) =
    fun x => (fun r => sgn (c ⬝ᵥ lt r)) (Equiv.subtypeUnivEquiv (fun x : Λ => mem_univ x) x) from rfl,
    this]
  exact hw c hc

section Net

variable {b B : ℕ} (N : Net b B)

/-- The address gates of the linear layers. -/
def gates : Finset (ℕ × ℕ) :=
  (range 4).biUnion fun l => ((range (N.width l)).filter fun i => N.AddrDep l i).image fun i => (l, i)

theorem mem_gates (g : ℕ × ℕ) : g ∈ gates N ↔ g.1 < 4 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2 := by
  unfold gates
  simp only [mem_biUnion, mem_range, mem_image, mem_filter]
  constructor
  · rintro ⟨l, hl, i, ⟨hi, hd⟩, rfl⟩
    exact ⟨hl, hi, hd⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨g.1, h1, g.2, ⟨h2, h3⟩, rfl⟩

theorem card_gates : (gates N).card ≤ ∑ l ∈ range 4, N.width l := by
  unfold gates
  refine card_biUnion_le.trans (sum_le_sum fun l _ => ?_)
  exact card_image_le.trans ((card_filter_le _ _).trans (by rw [card_range]))

/-- The dimension parameter of a configuration. -/
def dOf (k : ℕ) (c : Finset (Fin B × Fin b) × Finset (ℕ × ℕ)) : ℕ :=
  min (Nat.log 2 (N.kerSet c.1 c.2.toList).card) (d1 k b)

/-- The configurations. -/
def cfgs (k : ℕ) (Bk : ℝ) : Finset (Finset (Fin B × Fin b) × Finset (ℕ × ℕ)) :=
  (univ ×ˢ (gates N).powerset).filter fun c =>
    c.1.card ≤ capH b ∧ 2 * c.2.card ≤ c.1.card ∧ x0 k b + Bk * ell k b ≤ dOf N k c

theorem cfgs_le3 {k : ℕ} {Bk : ℝ} {c : Finset (Fin B × Fin b) × Finset (ℕ × ℕ)}
    (hc : c ∈ cfgs N k Bk) : ∀ g ∈ c.2, g.1 ≤ 3 := by
  intro g hg
  have h1 := mem_powerset.mp (mem_product.mp (mem_filter.mp hc).1).2 hg
  have := ((mem_gates N g).mp h1).1
  omega

theorem dOf_eq {k : ℕ} (c : Finset (Fin B × Fin b) × Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ c.2, g.1 ≤ 3) :
    dOf N k c = min (pdim N c.1 c.2 hΓ) (d1 k b) := by
  unfold dOf pdim
  rw [card_kerSet_eq N c.1 c.2 hΓ, Nat.log_pow (by norm_num)]

/-- `m ≤ |Γ| + p`. -/
theorem card_le_pdim (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 3) :
    S.card ≤ Γ.card + pdim N S Γ hΓ := by
  have h := N.card_kerSet_ge S Γ.toList (fun g hg => hΓ g (mem_toList.mp hg))
  rw [card_kerSet_eq N S Γ hΓ, length_toList, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

end Net

/-! ### The data of a configuration -/

section Data

variable {k' : ℕ} {CR ck Bk : ℝ} {b B : ℕ} (N : Net b B) {rows1 rows2 coefs : List ℕ}

theorem card_rows_le {CR : ℝ} (hG : GoodBase N rows1 rows2 coefs CR) :
    (Fintype.card (Fin rows1.length × Fin rows2.length) : ℝ) ≤ ((2 : ℝ) ^ b) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h1 : (rows1.length : ℝ) ≤ 2 ^ b := by exact_mod_cast hG.rows1_le
  have h2 : (rows2.length : ℝ) ≤ 2 ^ b := by exact_mod_cast hG.rows2_le
  push_cast
  rw [sq]
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

theorem rows_nonempty {CR : ℝ} (hG : GoodBase N rows1 rows2 coefs CR) :
    Nonempty (Fin rows1.length × Fin rows2.length) :=
  ⟨(⟨0, List.length_pos_iff.mpr hG.rows1_ne⟩, ⟨0, List.length_pos_iff.mpr hG.rows2_ne⟩)⟩

/-- **Choice of `E` and of the good rows** for one configuration. -/
theorem cfg_data (hG : GoodBase N rows1 rows2 coefs CR) (hRg : Regime k' CR ck Bk b)
    (c : Finset (Fin B × Fin b) × Finset (ℕ × ℕ)) (hc : c ∈ cfgs N (k' + 2) Bk) :
    ∃ A : Matrix (Fin (pdim N c.1 c.2 (cfgs_le3 N hc))) (Fin (dOf N (k' + 2) c)) (ZMod 2),
      Function.Injective A.mulVec ∧ ∃ G : Finset (Fin rows1.length × Fin rows2.length),
        G.Nonempty ∧
        (Fintype.card (Fin rows1.length × Fin rows2.length) : ℝ) - G.card ≤
          2 * bet b * Fintype.card (Fin rows1.length × Fin rows2.length) ∧
        FS (nu (ltRow N c.1 c.2 (cfgs_le3 N hc) A) G) (gam b) := by
  set hΓ := cfgs_le3 N hc
  have hdp : dOf N (k' + 2) c ≤ pdim N c.1 c.2 hΓ := by
    rw [dOf_eq N c hΓ]; exact min_le_left _ _
  have hcf := (mem_filter.mp hc).2
  have hne := rows_nonempty N hG
  have hβ0 : 0 ≤ bet b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hsm : (c.1.card : ℝ) ≤ ((2 : ℝ) ^ b) ^ (0.55 : ℝ)
  · have hw := fs_wRow_fine N hG c.1 hsm c.2 hΓ
    obtain ⟨A, hA, hfs⟩ := dir_small (wRow N c.1 c.2 hΓ rows1 rows2) hw hdp
    refine ⟨A, hA, univ, univ_nonempty, ?_, ?_⟩
    · rw [card_univ, sub_self]; positivity
    · exact fs_univ _ (fs_mono hfs hRg.fine)
  · push Not at hsm
    have hw : FS (wRow N c.1 c.2 hΓ rows1 rows2) (bet b) := fs_wRow N hG c.1 hcf.1 c.2 hΓ
    have hm2 : c.1.card ≤ 2 * pdim N c.1 c.2 hΓ := by
      have := card_le_pdim N c.1 c.2 hΓ
      omega
    have h2p : ((2 : ℝ) ^ b) ^ (0.55 : ℝ) < 2 * (pdim N c.1 c.2 hΓ : ℝ) := by
      have : (c.1.card : ℝ) ≤ 2 * (pdim N c.1 c.2 hΓ : ℝ) := by exact_mod_cast hm2
      linarith
    obtain ⟨hρ, hremb⟩ := hRg.rem _ h2p
    have hh := hRg.hoef _ (dOf N (k' + 2) c) _ h2p (min_le_right _ _) (card_rows_le N hG)
    obtain ⟨A, hA, G, hGne, hGc, hfs⟩ := dir_large (wRow N c.1 c.2 hΓ rows1 rows2) hw hβ0 _ hρ
      (gam b) hRg.hγ0 hRg.hγ1 (by linarith [hRg.hβ]) hh
    refine ⟨A, hA, G, hGne, hGc.trans ?_, hfs⟩
    exact mul_le_mul_of_nonneg_right hremb (Nat.cast_nonneg _)

/-- Every nonzero table has at least `W0` active entries. -/
theorem w_ge (hG : GoodBase N rows1 rows2 coefs CR) (hRg : Regime k' CR ck Bk b)
    (y : Word b → Bool) (hy : y ≠ Net.zeroTable) : W0 b ≤ N.coefWeight coefs y := by
  by_cases ht : (tableWeight y : ℝ) ≤ 2 ^ b / (b : ℝ) ^ (0.05 : ℝ)
  · exact hRg.w32.trans (hG.weight32 y hy ht)
  · push Not at ht
    have h8 : ((8 * tableWeight y : ℕ) : ℝ) ≤ N.coefWeight coefs y := by
      exact_mod_cast hG.weight8 y
    push_cast at h8
    linarith [hRg.w8]

end Data

/-! ### The two terms -/

theorem t1_term (η q W : ℝ) (w ty : ℕ) (hq0 : 0 ≤ q) (hq : q ≤ η) (h4 : 0 < 4 * η)
    (h41 : 4 * η ≤ 1) (hW : W ≤ w) (h8 : 8 * ty ≤ w) :
    (2 : ℝ) ^ w * q ^ (w / 2) ≤ 2 * (4 * η) ^ (W / 4 - 1 / 2) * (16 * η ^ 2) ^ ty := by
  have hη : 0 ≤ η := by linarith
  have h1 : q ^ (w / 2) ≤ η ^ (w / 2) := pow_le_pow_left₀ hq0 hq _
  have h2 : (2 : ℝ) ^ w ≤ 2 * 4 ^ (w / 2) := by
    have hw : w ≤ 2 * (w / 2) + 1 := by omega
    calc (2 : ℝ) ^ w ≤ 2 ^ (2 * (w / 2) + 1) := pow_le_pow_right₀ (by norm_num) hw
      _ = 2 * 4 ^ (w / 2) := by rw [pow_succ, pow_mul]; norm_num; ring
  have h3 : (2 : ℝ) ^ w * q ^ (w / 2) ≤ 2 * (4 * η) ^ (w / 2) := by
    calc (2 : ℝ) ^ w * q ^ (w / 2) ≤ (2 * 4 ^ (w / 2)) * η ^ (w / 2) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 2 * (4 * η) ^ (w / 2) := by rw [mul_pow]; ring
  have hexp : W / 4 - 1 / 2 + ((2 * ty : ℕ) : ℝ) ≤ ((w / 2 : ℕ) : ℝ) := by
    have hw2 : (w : ℝ) ≤ 2 * ((w / 2 : ℕ) : ℝ) + 1 := by
      have : w ≤ 2 * (w / 2) + 1 := by omega
      exact_mod_cast this
    have h8' : (8 * ty : ℝ) ≤ w := by exact_mod_cast h8
    push_cast
    linarith
  have h5 : (4 * η) ^ (w / 2) ≤ (4 * η) ^ (W / 4 - 1 / 2) * (16 * η ^ 2) ^ ty := by
    rw [← Real.rpow_natCast (4 * η) (w / 2)]
    refine (Real.rpow_le_rpow_of_exponent_ge h4 h41 hexp).trans (le_of_eq ?_)
    rw [Real.rpow_add h4, Real.rpow_natCast, pow_mul]
    congr 1
    ring
  linarith

/-- The second term: `2^a / 2^D · 2^e ≤ 2^(-Z)` once `a + e + Z ≤ D`. -/
theorem t2_term (a e D : ℕ) (Z : ℝ) (h : (a : ℝ) + e + Z ≤ D) :
    (2 : ℝ) ^ a / 2 ^ D * 2 ^ e ≤ 1 / (2 : ℝ) ^ Z := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, div_mul_eq_mul_div,
    ← Real.rpow_add two_pos, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-! ### Sums over tables and configurations -/

theorem sum_y_weight (b : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (∑ y ∈ univ.filter (fun y : Word b → Bool => y ≠ Net.zeroTable),
      z ^ tableWeight y) ≤ Real.exp (z * 2 ^ b) := by
  calc (∑ y ∈ univ.filter (fun y : Word b → Bool => y ≠ Net.zeroTable), z ^ tableWeight y)
      ≤ ∑ y : Word b → Bool, z ^ tableWeight y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (1 + z) ^ Fintype.card (Word b) := sum_pow_weight z
    _ ≤ Real.exp z ^ Fintype.card (Word b) := by
        gcongr
        linarith [Real.add_one_le_exp z]
    _ = Real.exp (z * 2 ^ b) := by
        rw [← Real.exp_nat_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        ring_nf

theorem card_y (b : ℕ) :
    ((univ.filter (fun y : Word b → Bool => y ≠ Net.zeroTable)).card : ℝ) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ b) := by
  have h : (univ.filter (fun y : Word b → Bool => y ≠ Net.zeroTable)).card ≤ 2 ^ (2 ^ b) := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  calc ((univ.filter (fun y : Word b → Bool => y ≠ Net.zeroTable)).card : ℝ)
      ≤ ((2 ^ (2 ^ b) : ℕ) : ℝ) := by exact_mod_cast h
    _ = (2 : ℝ) ^ ((2 : ℝ) ^ b) := by
        rw [show (2 : ℝ) ^ b = ((2 ^ b : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
        push_cast
        rfl

/-- `(1 + t)^n ≤ exp(n t)`. -/
theorem one_add_pow_le (t : ℝ) (n : ℕ) (ht : 0 ≤ t) : (1 + t) ^ n ≤ Real.exp (n * t) := by
  rw [Real.exp_nat_mul]
  gcongr
  linarith [Real.add_one_le_exp t]

theorem card_small_le {ι : Type*} (X : Finset ι) (j : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((X.powerset.filter fun s => s.card ≤ j).card : ℝ) ≤ (1 / t) ^ j * Real.exp (X.card * t) := by
  have h := card_small_subsets X j t ht0 ht1
  have h2 := one_add_pow_le t X.card ht0.le
  have htj : 0 < t ^ j := by positivity
  have h3 : ((X.powerset.filter fun s => s.card ≤ j).card : ℝ) ≤ Real.exp (X.card * t) / t ^ j := by
    rw [le_div_iff₀ htj]; exact h.trans h2
  refine h3.trans (le_of_eq ?_)
  rw [_root_.one_div_pow]
  ring

section Count

variable {k' : ℕ} {CR ck Bk : ℝ} {b B : ℕ} (N : Net b B) {rows1 rows2 coefs : List ℕ}

theorem card_gates_le (hG : GoodBase N rows1 rows2 coefs CR) :
    ((gates N).card : ℝ) ≤ CR * 2 ^ b :=
  le_trans (by exact_mod_cast card_gates N) hG.size

theorem card_coords_le (hG : GoodBase N rows1 rows2 coefs CR) :
    ((univ : Finset (Fin B × Fin b)).card : ℝ) ≤ CR * 2 ^ b := by
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact hG.bits

theorem card_cfgs (hG : GoodBase N rows1 rows2 coefs CR) (hb : 1 ≤ b) :
    ((cfgs N (k' + 2) Bk).card : ℝ) ≤ (b : ℝ) ^ capH b * Real.exp (CR * 2 ^ b / b) *
      ((b : ℝ) ^ (capH b / 2) * Real.exp (CR * 2 ^ b / b)) := by
  have hsub : cfgs N (k' + 2) Bk ⊆
      ((univ : Finset (Fin B × Fin b)).powerset.filter fun S => S.card ≤ capH b) ×ˢ
        ((gates N).powerset.filter fun Γ => Γ.card ≤ capH b / 2) := by
    intro c hc
    obtain ⟨h1, h2, h3, -⟩ := mem_filter.mp hc
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h2⟩,
      mem_filter.mpr ⟨(mem_product.mp h1).2, ?_⟩⟩
    omega
  have hb0 : (0 : ℝ) < 1 / b := by have : (1 : ℝ) ≤ b := by exact_mod_cast hb
                                   positivity
  have hb1 : (1 : ℝ) / b ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hb)]; exact_mod_cast hb
  have e1 := card_small_le (univ : Finset (Fin B × Fin b)) (capH b) (1 / b) hb0 hb1
  have e2 := card_small_le (gates N) (capH b / 2) (1 / b) hb0 hb1
  rw [one_div_one_div] at e1 e2
  have hx1 : Real.exp ((univ : Finset (Fin B × Fin b)).card * (1 / b)) ≤
      Real.exp (CR * 2 ^ b / b) := by
    gcongr
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (card_coords_le N hG) (by positivity)
  have hx2 : Real.exp ((gates N).card * (1 / b)) ≤ Real.exp (CR * 2 ^ b / b) := by
    gcongr
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (card_gates_le N hG) (by positivity)
  calc ((cfgs N (k' + 2) Bk).card : ℝ)
      ≤ (((univ : Finset (Fin B × Fin b)).powerset.filter fun S => S.card ≤ capH b).card : ℝ) *
          ((gates N).powerset.filter fun Γ => Γ.card ≤ capH b / 2).card := by
        rw [← Nat.cast_mul, ← card_product]
        exact_mod_cast card_le_card hsub
    _ ≤ _ := by
        refine mul_le_mul (e1.trans ?_) (e2.trans ?_) (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hx1 (by positivity)
        · exact mul_le_mul_of_nonneg_left hx2 (by positivity)

theorem sum_cfgs_t2 (hG : GoodBase N rows1 rows2 coefs CR) (hCR : 0 ≤ CR) :
    (∑ c ∈ cfgs N (k' + 2) Bk, 1 / (2 : ℝ) ^ ((3 * b + 1) * c.1.card + 3 + 3 * CR : ℝ)) ≤ 1 / 8 := by
  set M : ℝ := 2 ^ b with hM
  have hM0 : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) ≤ M := one_le_pow₀ (by norm_num)
  set r : ℝ := 1 / 2 ^ (3 * b + 1) with hr
  set K : ℝ := 1 / 8 * (1 / (2 : ℝ) ^ (3 * CR)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ m : ℕ, 1 / (2 : ℝ) ^ ((3 * b + 1) * m + 3 + 3 * CR : ℝ) = r ^ m * K := by
    intro m
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
    rw [show ((3 * b + 1) * m : ℝ) = (((3 * b + 1) * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hr, hK, div_pow, one_pow, ← pow_mul]
    field_simp
    norm_num
    ring_nf
  simp only [hterm]
  set X := (univ : Finset (Fin B × Fin b)) with hX
  set P := (X.powerset ×ˢ (gates N).powerset).filter fun c => c.2.card ≤ c.1.card with hP
  have hsub : cfgs N (k' + 2) Bk ⊆ P := by
    intro c hc
    obtain ⟨h1, -, h3, -⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),
      (mem_product.mp h1).2⟩, by omega⟩
  have hG' : ∀ j : ℕ, (((gates N).powerset.filter fun Γ => Γ.card ≤ j).card : ℝ) ≤
      M ^ j * Real.exp CR := by
    intro j
    have h := card_small_le (gates N) j (1 / M) (by positivity) (by rw [div_le_one hM0]; exact hM1)
    rw [one_div_one_div] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    gcongr
    rw [mul_one_div, div_le_iff₀ hM0]
    exact card_gates_le N hG
  calc (∑ c ∈ cfgs N (k' + 2) Bk, r ^ c.1.card * K)
      ≤ ∑ c ∈ P, r ^ c.1.card * K :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ S ∈ X.powerset, (((gates N).powerset.filter fun Γ => Γ.card ≤ S.card).card : ℝ) *
          (r ^ S.card * K) := by
        rw [hP, sum_filter, sum_product]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ X.powerset, M ^ S.card * Real.exp CR * (r ^ S.card * K) :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hG' S.card) (by positivity)
    _ = Real.exp CR * K * ∑ S ∈ X.powerset, (M * r) ^ S.card := by
        rw [mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [mul_pow]; ring
    _ = Real.exp CR * K * (1 + M * r) ^ X.card := by rw [sum_pow_card_powerset]
    _ ≤ Real.exp CR * K * Real.exp CR := by
        refine mul_le_mul_of_nonneg_left ((one_add_pow_le _ _ (by positivity)).trans ?_)
          (by positivity)
        gcongr
        have hXc := card_coords_le N hG
        rw [← hX] at hXc
        have hMr : M * r ≤ 1 / M := by
          rw [hr, hM, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
            ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc (X.card : ℝ) * (M * r) ≤ (CR * M) * (1 / M) :=
              mul_le_mul hXc hMr (by positivity) (by positivity)
          _ = CR := by field_simp
    _ = Real.exp (2 * CR) / (8 * (2 : ℝ) ^ (3 * CR)) := by
        rw [hK, show 2 * CR = CR + CR by ring, Real.exp_add]
        field_simp
    _ ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        have h2 : Real.exp (2 * CR) ≤ (2 : ℝ) ^ (3 * CR) := by
          rw [Real.rpow_def_of_pos two_pos]
          refine Real.exp_le_exp.mpr ?_
          have := Real.log_two_gt_d9
          nlinarith [mul_le_mul_of_nonneg_left this.le hCR]
        linarith

end Count

/-- From `a^n < 2^-u` and `t n ≤ u` to `a ≤ 2^-t`. -/
theorem le_of_pow_lt (a t : ℝ) (n u : ℕ) (hn : 0 < n) (h : a ^ n < 1 / 2 ^ u)
    (hu : t * n ≤ u) : a ≤ (2 : ℝ) ^ (-t) := by
  by_contra hlt
  push Not at hlt
  have h1 : ((2 : ℝ) ^ (-t)) ^ n < a ^ n :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  have h2 : (1 : ℝ) / 2 ^ u ≤ ((2 : ℝ) ^ (-t)) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-t)) n, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 : ℝ) u, one_div, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  linarith

/-! ### The chosen data and the count of bad choices -/

section Final

variable {k' : ℕ} {CR ck Bk : ℝ} {b B : ℕ} (N : Net b B) {rows1 rows2 coefs : List ℕ}
  (hG : GoodBase N rows1 rows2 coefs CR) (hRg : Regime k' CR ck Bk b)

/-- The chosen coordinate matrix of a configuration. -/
def cA (c : cfgs N (k' + 2) Bk) :
    Matrix (Fin (pdim N c.1.1 c.1.2 (cfgs_le3 N c.2))) (Fin (dOf N (k' + 2) c.1)) (ZMod 2) :=
  Classical.choose (cfg_data N hG hRg c.1 c.2)

theorem cA_spec (c : cfgs N (k' + 2) Bk) :
    Function.Injective (cA N hG hRg c).mulVec ∧ ∃ G : Finset (Fin rows1.length × Fin rows2.length),
      G.Nonempty ∧
      (Fintype.card (Fin rows1.length × Fin rows2.length) : ℝ) - G.card ≤
        2 * bet b * Fintype.card (Fin rows1.length × Fin rows2.length) ∧
      FS (nu (ltRow N c.1.1 c.1.2 (cfgs_le3 N c.2) (cA N hG hRg c)) G) (gam b) :=
  Classical.choose_spec (cfg_data N hG hRg c.1 c.2)

/-- The chosen good rows of a configuration. -/
def cG (c : cfgs N (k' + 2) Bk) : Finset (Fin rows1.length × Fin rows2.length) :=
  Classical.choose (cA_spec N hG hRg c).2

theorem cG_spec (c : cfgs N (k' + 2) Bk) :
    (cG N hG hRg c).Nonempty ∧
      (Fintype.card (Fin rows1.length × Fin rows2.length) : ℝ) - (cG N hG hRg c).card ≤
        2 * bet b * Fintype.card (Fin rows1.length × Fin rows2.length) ∧
      FS (nu (ltRow N c.1.1 c.1.2 (cfgs_le3 N c.2) (cA N hG hRg c)) (cG N hG hRg c)) (gam b) :=
  Classical.choose_spec (cA_spec N hG hRg c).2

/-- The restricted rows of a configuration. -/
def cLt (c : cfgs N (k' + 2) Bk) (r : Fin rows1.length × Fin rows2.length) :
    Vec (dOf N (k' + 2) c.1) :=
  ltRow N c.1.1 c.1.2 (cfgs_le3 N c.2) (cA N hG hRg c) r

/-- The bad choices for a configuration. -/
def badC (c : cfgs N (k' + 2) Bk) : Finset (Fin coefs.length → Fin (k' + 2) →
    Fin rows1.length × Fin rows2.length) :=
  (univ.filter fun y : Word b → Bool => y ≠ Net.zeroTable).biUnion fun y =>
    badSel k' (cLt N hG hRg c) (actSet N coefs y) (uOf k' ck b (dOf N (k' + 2) c.1))

/-- **One configuration and one table.** -/
theorem badSel_le (c : cfgs N (k' + 2) Bk) (y : Word b → Bool) (hy : y ≠ Net.zeroTable) :
    ((badSel k' (cLt N hG hRg c) (actSet N coefs y) (uOf k' ck b (dOf N (k' + 2) c.1))).card : ℝ) ≤
      (Fintype.card (Fin rows1.length × Fin rows2.length) : ℝ) ^ ((k' + 2) * coefs.length) *
        (2 * (4 * eta k' b) ^ (W0 b / 4 - 1 / 2) * (16 * eta k' b ^ 2) ^ tableWeight y +
          1 / (2 : ℝ) ^ ((2 : ℝ) ^ b + ((3 * b + 1) * c.1.1.card + 3 + 3 * CR))) := by
  obtain ⟨hGne, hGc, hfs⟩ := cG_spec N hG hRg c
  set d := dOf N (k' + 2) c.1 with hd
  have hd1 : d ≤ d1 (k' + 2) b := min_le_right _ _
  set w := (actSet N coefs y).card with hwdef
  have hw : W0 b ≤ w := by rw [hwdef, card_actSet]; exact w_ge N hG hRg y hy
  have hw8 : 8 * tableWeight y ≤ w := by rw [hwdef, card_actSet]; exact hG.weight8 y
  have hg' : 2 * (KK k' * (d + 1) ^ (k' + 1) + 1) ≤ w := by
    have h1 := (hRg.hg d hd1).trans hw
    exact_mod_cast h1
  have hwpos : 0 < w := by omega
  have hcard : Fintype.card (KSub d (k' + 2)) = d.choose (k' + 2) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  set R := 2 * d.choose (k' + 2) / w + 1 with hRdef
  have hR' : 2 * Fintype.card (KSub d (k' + 2)) ≤ R * w := by
    rw [hcard, hRdef, add_mul, one_mul]
    exact (Nat.lt_div_mul_add hwpos).le
  have hγR : gam b * 2 ^ (R + (k' + 2)) ≤ 1 := hRg.hR d hd1 w hw
  have hS := sample_bound (cLt N hG hRg c) (cG N hG hRg c) hGne (gam b) hfs hRg.hγ0.le
    (actSet N coefs y) (uOf k' ck b d) R hg' hR' hγR
  refine hS.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · -- the goodness term
    set nΛ : ℝ := (Fintype.card (Fin rows1.length × Fin rows2.length) : ℝ) with hnΛ
    have hΛpos : (0 : ℝ) < nΛ := by
      have := rows_nonempty N hG
      rw [hnΛ]
      exact_mod_cast Fintype.card_pos
    set x : ℝ := (cG N hG hRg c).card / nΛ with hx
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one hΛpos, hnΛ]; exact_mod_cast card_le_univ _
    have hx0 : 0 ≤ x := by positivity
    have hβ := hRg.hβ
    have hx2 : 1 - 2 * bet b ≤ x := by
      rw [hx, le_div_iff₀ hΛpos]; linarith
    have hq0 : 0 ≤ 1 - x ^ (k' + 2) := by
      have := pow_le_one₀ hx0 hx1 (n := k' + 2); linarith
    have hq : 1 - x ^ (k' + 2) ≤ eta k' b := by
      have h1 : 1 + ((k' + 2 : ℕ) : ℝ) * (-(2 * bet b)) ≤ (1 + -(2 * bet b)) ^ (k' + 2) :=
        one_add_mul_le_pow (by linarith [Real.rpow_nonneg (Nat.cast_nonneg b) (-(1 / 8 : ℝ))]) _
      have h2 : (1 + -(2 * bet b)) ^ (k' + 2) ≤ x ^ (k' + 2) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      unfold eta
      linarith
    exact t1_term (eta k' b) _ (W0 b) w (tableWeight y) hq0 hq hRg.heta.1 hRg.heta.2 hw hw8
  · -- the anticoncentration term
    rw [hcard]
    refine t2_term _ _ _ _ ?_
    have hcf := (mem_filter.mp c.2).2
    have hΓ := cfgs_le3 N c.2
    have hm2d : d < d1 (k' + 2) b → c.1.1.card ≤ 2 * d := by
      intro hlt
      have hdp : d = min (pdim N c.1.1 c.1.2 hΓ) (d1 (k' + 2) b) := dOf_eq N c.1 hΓ
      have hpd : d = pdim N c.1.1 c.1.2 hΓ := by
        rw [hdp] at hlt ⊢
        exact min_eq_left (le_of_lt (lt_of_not_ge fun h => by
          rw [min_eq_right h] at hlt; exact lt_irrefl _ hlt))
      have := card_le_pdim N c.1.1 c.1.2 hΓ
      omega
    have ht2 := hRg.t2 d c.1.1.card hcf.2.2 hd1 hm2d hcf.1
    push_cast
    nlinarith [ht2]

/-- **Few bad choices.** -/
theorem card_bad_lt (hCR : 0 ≤ CR) :
    ((cfgs N (k' + 2) Bk).attach.biUnion (badC N hG hRg)).card <
      Fintype.card (Fin coefs.length → Fin (k' + 2) → Fin rows1.length × Fin rows2.length) := by
  set nΛ : ℝ := (Fintype.card (Fin rows1.length × Fin rows2.length) : ℝ) with hnΛ
  set Lp : ℝ := nΛ ^ ((k' + 2) * coefs.length) with hLp
  have hΛpos : (0 : ℝ) < nΛ := by
    have := rows_nonempty N hG
    rw [hnΛ]
    exact_mod_cast Fintype.card_pos
  have hLp0 : 0 < Lp := by positivity
  set Y := univ.filter fun y : Word b → Bool => y ≠ Net.zeroTable with hY
  set T1c : ℝ := 2 * (4 * eta k' b) ^ (W0 b / 4 - 1 / 2) with hT1c
  have hT1c0 : 0 ≤ T1c := by
    have := hRg.heta.1
    positivity
  set T2 : cfgs N (k' + 2) Bk → ℝ := fun c =>
    1 / (2 : ℝ) ^ ((2 : ℝ) ^ b + ((3 * b + 1) * c.1.1.card + 3 + 3 * CR)) with hT2
  have hη2 : 0 ≤ 16 * eta k' b ^ 2 := by positivity
  have hstep : (((cfgs N (k' + 2) Bk).attach.biUnion (badC N hG hRg)).card : ℝ) ≤
      ∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y,
        Lp * (T1c * (16 * eta k' b ^ 2) ^ tableWeight y + T2 c) := by
    have hnat : ((cfgs N (k' + 2) Bk).attach.biUnion (badC N hG hRg)).card ≤
        ∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y,
          (badSel k' (cLt N hG hRg c) (actSet N coefs y) (uOf k' ck b (dOf N (k' + 2) c.1))).card :=
      card_biUnion_le.trans (sum_le_sum fun c _ => card_biUnion_le)
    refine (Nat.cast_le.mpr hnat).trans ?_
    push_cast
    refine sum_le_sum fun c _ => sum_le_sum fun y hy => ?_
    exact badSel_le N hG hRg c y (mem_filter.mp hy).2
  have hsum1 : (∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y,
      T1c * (16 * eta k' b ^ 2) ^ tableWeight y) ≤ 1 / 4 := by
    rw [sum_const, card_attach, nsmul_eq_mul, ← mul_sum]
    have h1 := sum_y_weight b (16 * eta k' b ^ 2) hη2
    have h2 := card_cfgs (k' := k') (Bk := Bk) N hG (by have := hRg.hb; omega)
    refine le_trans ?_ hRg.t1
    calc ((cfgs N (k' + 2) Bk).card : ℝ) * (T1c * ∑ y ∈ Y, (16 * eta k' b ^ 2) ^ tableWeight y)
        ≤ ((b : ℝ) ^ capH b * Real.exp (CR * 2 ^ b / b) *
            ((b : ℝ) ^ (capH b / 2) * Real.exp (CR * 2 ^ b / b))) *
          (T1c * Real.exp (16 * eta k' b ^ 2 * 2 ^ b)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hT1c0)
            (mul_nonneg hT1c0 (sum_nonneg fun _ _ => by positivity)) (by positivity)
      _ = _ := by rw [hT1c]
  have hsum2 : (∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y, T2 c) ≤ 1 / 8 := by
    have hc : ∀ c : cfgs N (k' + 2) Bk, ∑ y ∈ Y, T2 c ≤
        1 / (2 : ℝ) ^ ((3 * b + 1) * c.1.1.card + 3 + 3 * CR : ℝ) := by
      intro c
      rw [sum_const, nsmul_eq_mul, hT2]
      simp only
      rw [Real.rpow_add two_pos, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      have := card_y b
      calc (Y.card : ℝ) * (2 : ℝ) ^ ((3 * b + 1) * c.1.1.card + 3 + 3 * CR : ℝ)
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ b) * (2 : ℝ) ^ ((3 * b + 1) * c.1.1.card + 3 + 3 * CR : ℝ) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc (∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y, T2 c)
        ≤ ∑ c ∈ (cfgs N (k' + 2) Bk).attach,
            1 / (2 : ℝ) ^ ((3 * b + 1) * c.1.1.card + 3 + 3 * CR : ℝ) :=
          sum_le_sum fun c _ => hc c
      _ = ∑ c ∈ cfgs N (k' + 2) Bk, 1 / (2 : ℝ) ^ ((3 * b + 1) * c.1.card + 3 + 3 * CR : ℝ) :=
          sum_attach (cfgs N (k' + 2) Bk)
            (fun c => 1 / (2 : ℝ) ^ ((3 * b + 1) * c.1.card + 3 + 3 * CR : ℝ))
      _ ≤ 1 / 8 := sum_cfgs_t2 N hG hCR
  have hcardsel : (Fintype.card (Fin coefs.length → Fin (k' + 2) →
      Fin rows1.length × Fin rows2.length) : ℝ) = Lp := by
    rw [hLp, hnΛ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm]
  have htot : (((cfgs N (k' + 2) Bk).attach.biUnion (badC N hG hRg)).card : ℝ) < Lp := by
    refine lt_of_le_of_lt hstep ?_
    have e : (∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y,
        Lp * (T1c * (16 * eta k' b ^ 2) ^ tableWeight y + T2 c)) =
        Lp * ((∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y,
          T1c * (16 * eta k' b ^ 2) ^ tableWeight y) +
          ∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y, T2 c) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_add_distrib, mul_sum]
    rw [e]
    have : Lp * ((∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y,
          T1c * (16 * eta k' b ^ 2) ^ tableWeight y) +
          ∑ c ∈ (cfgs N (k' + 2) Bk).attach, ∑ y ∈ Y, T2 c) ≤ Lp * (1 / 4 + 1 / 8) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hLp0.le
    linarith
  rw [← hcardsel] at htot
  exact_mod_cast htot

end Final

/-! ### The choice `sel` -/

theorem kerSet_toFinset {b B : ℕ} (N : Net b B) (S : Finset (Fin B × Fin b))
    (gs : List (ℕ × ℕ)) : N.kerSet S gs.toFinset.toList = N.kerSet S gs := by
  unfold Net.kerSet
  simp only [mem_toList, List.mem_toFinset]

/-- **The choice `sel` for one `b`.** -/
theorem sel_of_regime {k' : ℕ} {CR ck Bk : ℝ} {b B : ℕ} (N : Net b B)
    {rows1 rows2 coefs : List ℕ} (hG : GoodBase N rows1 rows2 coefs CR)
    (hRg : Regime k' CR ck Bk b) (hCR : 0 ≤ CR) :
    ∃ sel : ℕ → ℕ → ℕ × ℕ,
      (∀ i j, (sel i j).1 < rows1.length ∧ (sel i j).2 < rows2.length) ∧
      ∀ (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ)), S.card ≤ capH b →
        2 * gs.length ≤ S.card →
        (∀ g ∈ gs, g.1 ≤ 3 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2) →
        ∀ d : ℕ, d = min (Nat.log 2 (N.kerSet S gs).card) (d1 (k' + 2) b) →
        x0 (k' + 2) b + Bk * ell (k' + 2) b ≤ d →
        ∃ E : Finset (Fin B → Word b), E ⊆ N.kerSet S gs ∧ E.Nonempty ∧
          ∀ y : Word b → Bool, y ≠ Net.zeroTable → ∀ x : Fin B → Word b,
            |∑ v ∈ E, tableSign (N.polyVal (k' + 2) coefs rows1 rows2 sel (y, xorAddr x v))| ≤
              (2 : ℝ) ^ (-(ck * ((d : ℝ) - x0 (k' + 2) b))) * E.card := by
  obtain ⟨sel, -, hsel⟩ := exists_mem_notMem_of_card_lt_card
    ((card_bad_lt N hG hRg hCR).trans_eq (card_univ).symm)
  refine ⟨selN (k' + 2) sel, selN_lt N hG (k' + 2) sel, ?_⟩
  intro S gs hS hgs hok d hd hdge
  set Γ := gs.toFinset with hΓdef
  have hker := kerSet_toFinset N S gs
  have hΓ : ∀ g ∈ Γ, g.1 ≤ 3 := fun g hg => (hok g (List.mem_toFinset.mp hg)).1
  have hc : (S, Γ) ∈ cfgs N (k' + 2) Bk := by
    have hdd : dOf N (k' + 2) (S, Γ) = d := by
      rw [hd]; unfold dOf; rw [hker]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_powerset.mpr fun g hg => ?_⟩,
      hS, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hok g (List.mem_toFinset.mp hg)
      exact (mem_gates N g).mpr ⟨by omega, h2, h3⟩
    · have : Γ.card ≤ gs.length := List.toFinset_card_le gs
      simp only
      omega
    · rw [hdd]; exact hdge
  set c : cfgs N (k' + 2) Bk := ⟨(S, Γ), hc⟩ with hcdef
  have hdd : dOf N (k' + 2) c.1 = d := by
    rw [hd]; unfold dOf; rw [hker]
  subst hdd
  obtain ⟨hA, -⟩ := cA_spec N hG hRg c
  have hsub : Eset N S Γ hΓ (cA N hG hRg c) ⊆ N.kerSet S gs := by
    rw [← hker]; exact Eset_sub N S Γ hΓ _
  have hcardE : (Eset N S Γ hΓ (cA N hG hRg c)).card = Fintype.card (Vec (dOf N (k' + 2) c.1)) := by
    rw [card_Eset N S Γ hΓ _ hA, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨Eset N S Γ hΓ (cA N hG hRg c), hsub, ?_, ?_⟩
  · rw [← card_pos, hcardE]; exact Fintype.card_pos
  intro y hy x
  have hnot : sel ∉ badSel k' (cLt N hG hRg c) (actSet N coefs y)
      (uOf k' ck b (dOf N (k' + 2) c.1)) := by
    intro hmem
    apply hsel
    refine mem_biUnion.mpr ⟨c, mem_attach _ _, ?_⟩
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, hmem⟩
  have hgood := sample_good (cLt N hG hRg c) (actSet N coefs y)
    (uOf k' ck b (dOf N (k' + 2) c.1)) sel hnot (fun i j => alpha N rows1 rows2 x (sel i j))
  have hle := le_of_pow_lt _ (ck * ((dOf N (k' + 2) c.1 : ℝ) - x0 (k' + 2) b)) _ _
    (by positivity) hgood (by
      rw [uOf]
      refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
      push_cast
      ring)
  rw [sum_E_eq N S Γ hΓ hG (k' + 2) sel (cA N hG hRg c) hA y x, hcardE]
  have havg : (∑ c' : Vec (dOf N (k' + 2) c.1), sgn (∑ i ∈ actSet N coefs y, ∏ j : Fin (k' + 2),
      (alpha N rows1 rows2 x (sel i j) + ltRow N S Γ hΓ (cA N hG hRg c) (sel i j) ⬝ᵥ c'))) =
      (avg fun c' : Vec (dOf N (k' + 2) c.1) => sgn (∑ i ∈ actSet N coefs y,
        ∏ j : Fin (k' + 2), (alpha N rows1 rows2 x (sel i j) +
          cLt N hG hRg c (sel i j) ⬝ᵥ c'))) * Fintype.card (Vec (dOf N (k' + 2) c.1)) := by
    unfold avg
    rw [div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
    rfl
  rw [havg, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)

end

end Thm6S

end SelectiveLookup
