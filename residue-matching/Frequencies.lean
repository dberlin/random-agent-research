import ResidueMatching
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Use the complex roots themselves as indices. The weight `(Q/d)^2`
loses a second harmonic factor at the endpoints, affordable at the stated cutoff. -/
noncomputable section
namespace ResidueMatching
open Finset Real

def root (d : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / d)
lemma primitive {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (root d) d :=
  Complex.isPrimitiveRoot_exp d hd.ne'

lemma represent {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z^d = 1) :
    ∃ i < d, root d ^ i = z := by
  have : NeZero d := ⟨hd.ne'⟩
  exact (primitive hd).eq_pow_of_pow_eq_one hz

def roots (d : ℕ) := (range d).image fun i => root d ^ i
lemma mem_roots {d : ℕ} (hd : 0 < d) {z : ℂ} : z ∈ roots d ↔ z^d = 1 := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    rw [← pow_mul, mul_comm, pow_mul, (primitive hd).pow_eq_one, one_pow]
  · intro hz
    obtain ⟨i, hi, rfl⟩ := represent hd hz
    exact mem_image_of_mem _ (mem_range.mpr hi)

def spectrum (Q : ℕ) := (Icc 1 Q).biUnion roots
abbrev F (Q : ℕ) := ↥(spectrum Q)
variable {Q : ℕ}

lemma inF {z : ℂ} {d : ℕ} (hd : 0 < d) (hle : d ≤ Q) (hz : z^d = 1) : z ∈ spectrum Q :=
  mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hd,hle⟩, (mem_roots hd).mpr hz⟩

abbrev den (a : F Q) := orderOf (a : ℂ)
lemma den_bounds (a : F Q) : 0 < den a ∧ den a ≤ Q := by
  obtain ⟨d, h, hz⟩ := mem_biUnion.mp a.prop
  obtain ⟨hd, hle⟩ := mem_Icc.mp h
  have dvd := orderOf_dvd_of_pow_eq_one ((mem_roots hd).mp hz)
  exact ⟨Nat.pos_of_dvd_of_pos dvd hd, (Nat.le_of_dvd hd dvd).trans hle⟩
lemma cycle (a : F Q) : (a:ℂ)^den a = 1 := pow_orderOf_eq_one _
lemma unit_norm (a : F Q) : ‖(a:ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (cycle a) (den_bounds a).1.ne'
lemma unit_ne (a : F Q) : (a:ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)

def W (a : F Q) : ℝ := (Q:ℝ)^2 / (den a : ℝ)^2
lemma Wge (a : F Q) : 1 ≤ W a := by
  have hd := (den_bounds a).1
  rw [W, one_le_div (by positivity)]
  exact_mod_cast Nat.pow_le_pow_left (den_bounds a).2 2

def fee (z : ℂ) : ℝ := if z = 1 then 0 else 2 / ‖z-1‖
lemma fee_nn (z : ℂ) : 0 ≤ fee z := by unfold fee; split <;> positivity

lemma geometric (a b : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖∑ x ∈ Ico a b, z^x‖ ≤ fee z := by
  rw [sum_Ico_eq_sum_range]; simp_rw [pow_add]
  simp only [← mul_sum, norm_mul, norm_pow, hz, one_pow, one_mul, fee, hne, ↓reduceIte]
  rw [
    le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), ← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow, hz]; norm_num)

private lemma chord {j d : ℕ} (hj : 0 < j) (hjd : j < d) :
    2 * (min j (d-j) : ℕ) / (d:ℝ) ≤ ‖root d ^ j - 1‖ := by
  have hd : (0:ℝ) < d := by exact_mod_cast hj.trans hjd
  let t := π * j / d
  have he : root d ^ j = Complex.exp (Complex.I * ((2*t : ℝ) : ℂ)) := by
    unfold root t
    rw [← Complex.exp_nat_mul]
    push_cast; congr 1; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*t/2 = t by ring]
  have hπ := Real.pi_pos
  have hm : (2:ℝ) * ↑(min j (d-j)) ≤ d := by exact_mod_cast (show 2*min j (d-j) ≤ d by omega)
  have h := Real.mul_le_sin (by positivity : 0 ≤ π * ↑(min j (d-j)) / (d:ℝ))
    (by rw [div_le_div_iff₀ hd (by norm_num : (0:ℝ)<2)]; nlinarith)
  have eq : Real.sin (π * ↑(min j (d-j)) / d) = Real.sin t := by
    rcases le_total j (d-j) with le|le
    · rw [min_eq_left le]
    rw [min_eq_right le, Nat.cast_sub hjd.le, show π * ((d:ℝ)-j) / d = π-t by
      unfold t; field_simp, Real.sin_pi_sub]
  rw [eq, show 2 / π * (π * ↑(min j (d-j)) / d) = 2 * ↑(min j (d-j)) / (d:ℝ) by
    field_simp] at h
  exact h.trans ((by linarith [show 0 ≤ 2 * ↑(min j (d-j)) / (d:ℝ) by positivity] :
    Real.sin t ≤ 2 * Real.sin t).trans (le_abs_self _))

private lemma fee_index {j d : ℕ} (hj : 0 < j) (hjd : j < d) :
    fee (root d ^ j) ≤ (d:ℝ) * (↑(min j (d-j)) : ℝ)⁻¹ := by
  have hm : 0 < min j (d-j) := by omega
  have hd : (0:ℝ) < d := by exact_mod_cast hj.trans hjd
  have hm' : (0:ℝ) < ↑(min j (d-j)) := by exact_mod_cast hm
  have hc := chord hj hjd
  have pos : 0 < ‖root d ^ j - 1‖ := lt_of_lt_of_le (by positivity) hc
  unfold fee; split
  · positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ pos hm']
  rw [div_le_iff₀ (by positivity : (0:ℝ) < d)] at hc
  linarith

lemma fee_bound {z : ℂ} {d : ℕ} (hd : 0 < d) (hz : z^d = 1) : fee z ≤ d := by
  obtain ⟨j, h, rfl⟩ := represent hd hz
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp [fee]
  refine (fee_index hj h).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ min j (d-j) by omega))

lemma sum_over_roots {ι : Type} {s : Finset ι} (u : ι → ℂ) (inj : Function.Injective u)
    {d : ℕ} (hd : 0 < d) (h : ∀ a ∈ s, u a ^ d = 1) (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ a ∈ s, f (u a) ≤ ∑ j ∈ range d, f (root d ^ j) := by
  rw [← sum_image inj.injOn, ← sum_image (f := f) (g := fun j => root d ^ j)
    (show Set.InjOn (fun j => root d ^ j) ↑(range d) from fun _ hi _ hj =>
      (primitive hd).pow_inj (mem_range.mp hi) (mem_range.mp hj))]
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hf z)
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  exact (mem_roots hd).mpr (h a ha)

private lemma inv_sum {n d : ℕ} (hd : 0 < d) (hdn : d ≤ 2^n) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 d, (j:ℝ)⁻¹ ≤ 2*n := by
  have h := harmonic_le_one_add_log d
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<d) (by exact_mod_cast hdn : (d:ℝ) ≤ 2^n)
  rw [Real.log_pow] at hlog
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private lemma fee_sum {n d : ℕ} (hd : 0 < d) (hdn : d ≤ 2^n) (hn : 1 ≤ n) :
    ∑ j ∈ range d, (fee (root d ^ j) + 1) ≤ 5 * (n:ℝ) * d := by
  have h := inv_sum hd hdn hn
  have h1 : ∑ j ∈ Ico 1 d, (j:ℝ)⁻¹ ≤ 2*n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)) h
    exact Ico_subset_Icc_self
  have h2 : ∑ j ∈ Ico 1 d, ((d-j:ℕ):ℝ)⁻¹ ≤ 2*n := by
    refine le_trans ?_ h
    refine sum_le_sum_of_injOn (g := fun j : ℕ => (j:ℝ)⁻¹) (fun j => d-j) ?_ ?_
      (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
    · intro a ha b hb he
      simp only [mem_coe, mem_Ico] at ha hb; dsimp at he; omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [mem_Ico] at hj; rw [mem_Icc]; omega
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  have h0 : ∑ j ∈ range d, fee (root d ^ j) = ∑ j ∈ Ico 1 d, fee (root d ^ j) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hd]; simp [fee]
  rw [h0]
  have hs : ∑ j ∈ Ico 1 d, fee (root d ^ j) ≤ (d:ℝ) * (2*n+2*n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : (0:ℝ) ≤ d))
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hjl,hjr⟩ := mem_Ico.mp hj
    refine (fee_index hjl hjr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases min_choice j (d-j) with hm|hm
    · rw [hm]; exact le_add_of_nonneg_right (by positivity)
    · rw [hm]; exact le_add_of_nonneg_left (by positivity)
  nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

lemma budget {n : ℕ} (hn : 1 ≤ n) (h : Q ≠ 0) (hq : Q ≤ 2^n) :
    ∑ a : F Q, W a * (fee a + 1) ≤ 10 * (n:ℝ)^2 * Q^2 := by
  have hmap : ∀ a ∈ (univ : Finset (F Q)), den a ∈ Icc 1 Q :=
    fun a _ => mem_Icc.mpr (den_bounds a)
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, (5*(n:ℝ)*Q^2) * (d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      obtain ⟨dp, dl⟩ := mem_Icc.mp hd
      have hsum := sum_over_roots (s := univ.filter (fun a : F Q => den a = d))
        (fun a => a.val) Subtype.val_injective dp
        (fun a ha => (mem_filter.mp ha).2 ▸ cycle a) (fun z => fee z + 1)
        (fun z => by linarith [fee_nn z])
      calc
        _ = (Q:ℝ)^2 / d^2 * ∑ a ∈ univ.filter (fun a : F Q => den a = d), (fee a + 1) := by
          rw [mul_sum]; exact sum_congr rfl fun a ha => by rw [W, (mem_filter.mp ha).2]
        _ ≤ (Q:ℝ)^2 / d^2 * (5*n*d) := mul_le_mul_of_nonneg_left
          (hsum.trans (fee_sum dp (dl.trans hq) hn)) (by positivity)
        _ = _ := by have : 0 < d := dp; field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (inv_sum (Nat.pos_of_ne_zero h) hq hn) (by positivity :
        0 ≤ 5 * (n:ℝ) * Q^2)).trans_eq ?_
      ring
end ResidueMatching
