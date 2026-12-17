import Initial

/-! The matrix coefficients and residuals here use counting units. Only the
correcting columns are divided by the length of the interval. -/
noncomputable section
namespace ResidueMatching
open Finset
variable {n X Q : ℕ} {w : ℕ → ℝ} {R : Finset ℕ} {b : ℕ → ℝ}

private def basis (X : ℕ) (j : F Q) (p x : ℕ) : ℂ :=
  ((p^2:ℕ):ℂ) * hit (p^2) x * ((j:ℂ)^x)⁻¹ / (lengthR X:ℂ)

private lemma norm_basis (s : Scale n X Q) (j : F Q) {p : ℕ} (hp : p ∈ band n) (x : ℕ) :
    ‖basis X j p x‖ ≤ 4*(n:ℝ)^2/lengthR X := by
  have hL := zero_le_one.trans s.length
  have h : (p:ℝ)^2 ≤ 4*(n:ℝ)^2 := by exact_mod_cast
    (show p^2 ≤ 4*n^2 by nlinarith [(mem_band.mp hp).2.1])
  rw [basis,norm_div,norm_mul,norm_mul,norm_inv,norm_pow,unit_norm,one_pow,inv_one,mul_one,
    Complex.norm_natCast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hL,abs_of_nonneg (hit_nn _ _),Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ hL
  unfold hit; split
  · simpa using h
  · simp

private def matrix (X : ℕ) (w : ℕ → ℝ) (P : F Q → ℕ) : (F Q → ℂ) →ₗ[ℂ] (F Q → ℂ) where
  toFun u a := ∑ j, entry X w a j (P j)*u j
  map_add' u v := by ext a : 1; simp [mul_add,sum_add_distrib]
  map_smul' c u := by
    ext a : 1; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun j _ => by ring

private lemma response (P : F Q → ℕ) (u : F Q → ℂ) (a : F Q) :
    moment X (fun x => (w x:ℂ) * ∑ j, u j*basis X j (P j) x) a = matrix X w P u a := by
  simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,moment,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  rw [entry,AP,moment,mul_sum,Finset.sum_div,sum_mul]
  apply sum_congr rfl; intro x _
  rw [basis,div_pow]; ring

private lemma correct (s : Scale n X Q) (hw : Window n X w) (hb : Mixture X R b) :
    ∃ C : ℕ → ℂ, (∀ x, |(C x).re| ≤ B n x) ∧
      ∀ a : F Q, moment X (fun x => (w x:ℂ) * ((initial n R b x:ℂ) + C x)) a =
        ∑ x ∈ segment X, (a:ℂ)^x := by
  have ex (a : F Q) := missing_prime s.primes (den_bounds a).1
    ((Nat.pow_le_pow_left (den_bounds a).2 2).trans (s.qsq.trans_eq s.Xeq))
  choose P hP hm using ex
  let E := fun a j : F Q => entry X w a j (P j) - if a = j then (1:ℂ) else 0
  have repr (u : F Q → ℂ) (a : F Q) : matrix X w P u a - u a = ∑ j, E a j * u j := by
    simp [matrix,E,sub_mul,sum_sub_distrib,ite_mul]
  obtain ⟨u,hu,hs⟩ := solve W Wge (matrix X w P) E repr
    (fun j => column s hw j (hP j) (hm j)) (residual n X w R b)
  refine ⟨fun x => ∑ j, u j * basis X j (P j) x, ?_, ?_⟩
  · intro x
    by_cases h : A n x
    · have hn := s.np
      have hL : 0 < lengthR X := zero_lt_one.trans_le s.length
      have h0 := residual_est s hw hb
      have hu' : mass W u ≤ 40*(n:ℝ)^2*Q^2 := by linarith
      refine (correction_bound W Wge u (fun j => basis X j (P j) x)
        (4*(n:ℝ)^2/lengthR X) (by positivity) (fun j => norm_basis s j (hP j) x)).trans ?_
      refine (mul_le_mul_of_nonneg_left hu' (by positivity)).trans (le_trans ?_ (B_on h))
      field_simp
      linarith [s.tiny,show 0 ≤ (n:ℝ)^6*Q^2 by positivity]
    have h0 (j : F Q) : basis X j (P j) x = 0 := by
      have h' : ¬ (P j)^2 ∣ x := fun hx => h ⟨_,hP j,hx⟩
      simp [basis,hit,h']
    simp [h0,B_off h]
  intro a
  have he := response (X:=X) (w:=w) P u a
  rw [hu] at he
  simp only [moment] at he
  simp only [moment, mul_add, sum_add_distrib]
  rw [he,residual]
  change test X w a (initial n R b) + (_ - test X w a (initial n R b)) = _
  rw [add_sub_cancel]

/-- A probability law given by a nonnegative density relative to counting
probability on `[X/2,X)`. In particular, endpoints are not rounded to `1/d`. -/
structure Matches (X Q : ℕ) (ν : ℕ → ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ ν x
  nonempty : 0 < (segment X).card
  total : ∑ x ∈ segment X, ν x = (segment X).card
  residue : ∀ d : ℕ, 1 ≤ d → d ≤ Q → ∀ a : ℕ,
    ∑ x ∈ (segment X).filter (fun x => x % d = a % d), ν x =
      ((segment X).filter (fun x => x % d = a % d)).card

def expectation (X : ℕ) (f : ℕ → ℝ) := (∑ x ∈ segment X, f x) / (segment X).card

structure Prescribed (n X Q : ℕ) (R : Finset ℕ) (b ν w : ℕ → ℝ) : Prop extends Matches X Q ν where
  support : ∀ x, 0 < ν x → A n x ∨ 0 < H R b x
  exceptional : expectation X (fun x => if H R b x = 0 then ν x else 0) ≤ 8/(n:ℝ)^3
  upper : ∀ x, ν x ≤ 4 * H R b x + 4/n
  outside : ∀ x, ¬ A n x → ν x = w x * H R b x
  window : ∀ x, 0 ≤ w x ∧ w x ≤ 4
  plateau : ∀ x, 5*X ≤ 8*x → 4*x < 3*X → w x = 2

lemma construct (s : Scale n X Q) (hw : Window n X w) (hb : Mixture X R b) :
    ∃ ν, Prescribed n X Q R b ν w := by
  obtain ⟨C,hC,hm⟩ := correct s hw hb
  let ν := fun x => w x * (initial n R b x + (C x).re)
  have hbd (x) : 0 ≤ ν x ∧ ν x ≤ 2*H R b x + 4*B n x := by
    have hB := (B_le s.np x).trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by exact_mod_cast s.np))
    have h := reserve (w x) (B n x) (H R b x) (C x).re (hw.bounds x).1
      (by simpa using hB) (H_nn hb x) (hC x)
    exact ⟨h.1,h.2.trans (by nlinarith [(hw.bounds x).2,H_nn hb x,B_nn n x])⟩
  have off (x : ℕ) (h : ¬ A n x) : ν x = w x * H R b x := by
    have h0 : (C x).re = 0 := abs_nonpos_iff.mp ((hC x).trans_eq (B_off h))
    simp [ν,initial,h0,B_off h]
  have matchAll (d : ℕ) (hd : 1 ≤ d) (hle : d ≤ Q) (a : ℕ) :
      ∑ x ∈ (segment X).filter (fun x => x % d = a % d), ν x =
        ((segment X).filter (fun x => x % d = a % d)).card := by
    simpa [ν,Complex.mul_re] using residue_of_moments _ hm hd hle a
  have hL := s.length
  have hpos : (0:ℝ) < (segment X).card := by rw [s.size]; linarith
  refine ⟨ν, ⟨⟨fun x => (hbd x).1, by exact_mod_cast hpos,
    by simpa [Nat.mod_one] using matchAll 1 le_rfl s.qpos 0, matchAll⟩, ?_, ?_, ?_, off, ?_, hw.plateau⟩⟩
  · intro x hx
    by_cases ha : A n x
    · exact Or.inl ha
    right; rw [off x ha] at hx
    exact lt_of_le_of_ne (H_nn hb x) (by intro h; rw [← h,mul_zero] at hx; exact lt_irrefl _ hx)
  · unfold expectation
    rw [div_le_iff₀ hpos]
    calc
      _ ≤ ∑ x ∈ segment X, 4*B n x := by
        apply sum_le_sum; intro x _
        split
        · rename_i h; simpa [h] using (hbd x).2
        · exact mul_nonneg (by norm_num) (B_nn n x)
      _ ≤ _ := by
        rw [← mul_sum,s.size,lengthR]
        refine (mul_le_mul_of_nonneg_left (B_sum s) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
        ring
  · intro x
    rw [show (4:ℝ)/n = 4*(1/n) by ring]
    linarith [(hbd x).2,H_nn hb x,B_le s.np x]
  · intro x; exact ⟨(hw.bounds x).1, (hw.bounds x).2.trans (by norm_num)⟩

end ResidueMatching
