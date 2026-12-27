module

public import NOFSeries

@[expose] public section
noncomputable section
open Real Polynomial.Chebyshev
namespace NOF

/-- A monomial expansion certificate: all leaves have total degree ≤ n,
and the sum of absolute weights of leaves is ≤ b. Repeated monomials are
allowed; collecting them can only decrease the norm. -/
inductive Rep : ℕ → ℝ → (ℝ → ℝ → ℝ) → Prop where
  | atom (i j : ℕ) : Rep (i+j) 1 (fun x y => x^i * y^j)
  | add {n a b F G} : Rep n a F → Rep n b G → Rep n (a+b) (fun x y => F x y + G x y)
  | scale {n a F} (t : ℝ) : Rep n a F → Rep n (|t| * a) (fun x y => t * F x y)
  | mono {n m a b F} : Rep n a F → n ≤ m → a ≤ b → Rep m b F

namespace Rep
variable {n m : ℕ} {a b : ℝ} {F G : ℝ → ℝ → ℝ}

theorem nn (h : Rep n a F) : 0 ≤ a := by
  induction h with
  | mono _ _ e ih => exact ih.trans e
  | _ => positivity

theorem atom_mul (i j : ℕ) (h : Rep m b G) :
    Rep (i+j+m) b (fun x y => (x^i * y^j) * G x y) := by
  induction h with
  | atom p q =>
    convert atom (i+p) (j+q) using 1
    · omega
    · funext x y; simp only [pow_add]; ring
  | add _ _ ih ig => simp only [mul_add]; exact ih.add ig
  | scale t _ ih =>
    convert ih.scale t using 1
    funext x y; ring
  | mono _ h₁ h₂ ih => exact ih.mono (by omega) h₂

theorem mul (h : Rep n a F) (g : Rep m b G) : Rep (n+m) (a*b) (fun x y => F x y * G x y) := by
  induction h with
  | atom i j => rw [one_mul]; exact atom_mul i j g
  | add _ _ ih ig => simp only [add_mul]; exact ih.add ig
  | scale t _ ih => simp only [mul_assoc]; exact ih.scale t
  | mono _ h₁ h₂ ih => exact ih.mono (by omega) (mul_le_mul_of_nonneg_right h₂ g.nn)

theorem one : Rep 0 1 (fun _ _ => 1) := by simpa using atom 0 0

theorem plus : Rep 1 1 (fun x y => (x+y)/2) := by
  have h := ((atom 1 0).add (atom 0 1)).scale (1/2)
  norm_num at h
  convert h using 1; funext x y; ring

theorem minus : Rep 1 1 (fun x y => (x-y)/2) := by
  have h := ((atom 1 0).add ((atom 0 1).scale (-1))).scale (1/2)
  norm_num at h
  convert h using 1; funext x y; ring

end Rep

def β : ℝ := 1 + √2

theorem beta_one : 1 ≤ β := by unfold β; simp

theorem beta_sq : β ^ 2 = 2 * β + 1 := by
  unfold β; nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem T_rep {F : ℝ → ℝ → ℝ} (h : Rep 1 1 F) (n : ℕ) :
    Rep n (β^n) (fun x y => (T ℝ n).eval (F x y)) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using Rep.one
  | one => simpa using h.mono le_rfl beta_one
  | more n ih ih' =>
    have r := ((h.mul ih').scale 2).add ((ih.scale (-1)).mono (by omega : n ≤ 1+(n+1)) le_rfl)
    convert r using 1
    · omega
    · rw [pow_add β n 2, beta_sq, pow_succ]; norm_num; ring
    · funext x y
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring

theorem S_rep {F : ℝ → ℝ → ℝ} (h : Rep 1 1 F) (n : ℕ) :
    Rep (2*n) (β^(2*n)) (fun x y => S n (F x y)) := by
  induction n with
  | zero => simpa [S] using Rep.one
  | succ n ih =>
    have hc : |coeff n| ≤ 2/3 := by
      rw [coeff_abs, tail, tail]; push_cast
      have hn := Nat.cast_nonneg (α := ℝ) n
      field_simp; nlinarith
    have hb : 3 ≤ β ^ 2 := by rw [beta_sq]; linarith [beta_one]
    have hm : β^(2*n) + |coeff n| * β^(2*(n+1)) ≤ β^(2*(n+1)) := by
      have hp := one_le_pow₀ beta_one (n := 2*n)
      have hp' := one_le_pow₀ beta_one (n := 2*(n+1))
      have ha := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ β^(2*(n+1)))
      rw [Nat.mul_succ, pow_add] at ha ⊢
      nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ β^(2*n))]
    have r := (ih.mono (by omega : 2*n ≤ 2*(n+1)) le_rfl).add
      ((T_rep h (2*(n+1))).scale (coeff n))
    simpa only [S,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using r.mono le_rfl hm

theorem P_rep {F : ℝ → ℝ → ℝ} (h : Rep 1 1 F) (n : ℕ) :
    Rep (2*n) (β^(2*n)) (fun x y => P n (F x y)) := by
  have r := S_rep h n
  apply (r.scale (2/π)).mono le_rfl
  apply mul_le_of_le_one_left r.nn
  rw [abs_of_pos (by positivity : (0:ℝ) < 2/π), div_le_iff₀ pi_pos]
  linarith [pi_gt_three]

def rawQ (n : ℕ) (x y : ℝ) := 4 * (P n ((x+y)/2) * P n ((x-y)/2))
def Q (n : ℕ) (u v : ℝ) := rawQ n (√u) (√v)

def project (F : ℝ → ℝ → ℝ) (u v : ℝ) :=
  (F (√u) (√v) + F (-√u) (√v) + F (√u) (-√v) + F (-√u) (-√v)) / 4

/-- Project onto the two even exponents before substituting square roots. -/
theorem Rep.projected {F : ℝ → ℝ → ℝ} {n : ℕ} {a : ℝ} (h : Rep n a F) :
    ∃ G, Rep (n/2) a G ∧ ∀ u v, 0 ≤ u → 0 ≤ v → G u v = project F u v := by
  induction h with
  | atom i j =>
    by_cases hi : Even i
    · by_cases hj : Even j
      · obtain ⟨p,rfl⟩ := hi
        obtain ⟨q,rfl⟩ := hj
        refine ⟨_, (Rep.atom p q).mono (by omega) le_rfl, ?_⟩
        intro u v hu hv
        simp only [project, ← two_mul, pow_mul, neg_sq, sq_sqrt hu, sq_sqrt hv]; ring
      · refine ⟨_, (Rep.one.scale 0).mono (Nat.zero_le _) (by norm_num), ?_⟩
        intro u v _ _
        simp only [project, (Nat.not_even_iff_odd.mp hj).neg_pow]; ring
    · refine ⟨_, (Rep.one.scale 0).mono (Nat.zero_le _) (by norm_num), ?_⟩
      intro u v _ _
      simp only [project, (Nat.not_even_iff_odd.mp hi).neg_pow]; ring
  | add _ _ ih ig =>
    obtain ⟨_,h,he⟩ := ih
    obtain ⟨_,g,ge⟩ := ig
    refine ⟨_, h.add g, ?_⟩
    intro u v hu hv; simp only [he u v hu hv, ge u v hu hv, project]; ring
  | scale t _ ih =>
    obtain ⟨_,h,he⟩ := ih
    refine ⟨_, h.scale t, ?_⟩
    intro u v hu hv; simp only [he u v hu hv, project]; ring
  | mono _ hm ha ih =>
    obtain ⟨_,h,he⟩ := ih
    exact ⟨_, h.mono (by omega) ha, he⟩

theorem Q_rep (n : ℕ) : ∃ G, Rep (2*n) (4 * β^(4*n)) G ∧
    ∀ u v, 0 ≤ u → 0 ≤ v → G u v = Q n u v := by
  have h := (((P_rep Rep.plus n).mul (P_rep Rep.minus n)).scale 4).projected
  rw [← pow_add, show 2*n+2*n = 4*n by omega, show 4*n/2 = 2*n by omega, abs_of_pos (by norm_num : (0:ℝ)<4)] at h
  obtain ⟨G,hg,e⟩ := h
  refine ⟨G,hg,fun u v hu hv => ?_⟩
  rw [e u v hu hv]
  have pe (x : ℝ) : P n (-x) = P n x := by rw [P, P, S_even]
  change project (rawQ n) u v = rawQ n (√u) (√v)
  unfold project rawQ
  rw [show (-√u + √v)/2 = -((√u-√v)/2) by ring,
    show (-√u - √v)/2 = -((√u+√v)/2) by ring,
    show (-√u + -√v)/2 = -((√u+√v)/2) by ring,
    show (-√u - -√v)/2 = -((√u-√v)/2) by ring,
    sub_neg_eq_add, ← sub_eq_add_neg, pe, pe]
  ring

theorem delta_pos (n : ℕ) : 0 < delta n := mul_pos (by positivity) (tail_pos _)

theorem Q_error (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u+v ≤ 1) :
    abs (Q n u v - |u-v|) ≤ 4 * delta n * √(u+v) + 4 * delta n ^ 2 := by
  let s := (√u + √v)/2
  let t := (√u - √v)/2
  have hst : |s| + |t| ≤ √(u+v) := by
    rw [abs_of_nonneg (show 0 ≤ s by unfold s; positivity)]
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h, show s+t = √u by unfold s t; ring]
      exact sqrt_le_sqrt (by linarith)
    · rw [abs_of_nonpos h, show s + -t = √v by unfold s t; ring]
      exact sqrt_le_sqrt (by linarith)
  have h1 := sqrt_le_sqrt ha
  rw [sqrt_one] at h1
  have hs := P_error n (by linarith [abs_nonneg t] : |s| ≤ 1)
  have ht := P_error n (by linarith [abs_nonneg s] : |t| ≤ 1)
  have hd := delta_pos n
  have he : 4 * (|s| * |t|) = |u-v| := by
    rw [← abs_mul, ← abs_of_pos (by norm_num : (0:ℝ)<4), ← abs_mul]
    congr 1; unfold s t; nlinarith [sq_sqrt hu,sq_sqrt hv]
  change abs (4*(P n s * P n t) - |u-v|) ≤ _
  rw [← he, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hp : |P n t| ≤ |t| + delta n := by
    have := abs_sub_abs_le_abs_sub (P n t) |t|
    rw [abs_abs] at this
    linarith
  have h2 : abs (P n s * P n t - |s| * |t|) ≤ delta n * (|t| + delta n) + |s| * delta n := by
    rw [show P n s * P n t - |s| * |t| = (P n s - |s|)*P n t + |s| * (P n t - |t|) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_abs]
    exact add_le_add (mul_le_mul hs hp (abs_nonneg _) hd.le) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_left hst hd.le]

theorem Q_shift (n : ℕ) {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1) (ha : 0 < a) :
    abs (Q n u v - |u-v|) ≤ a * (u+v) + (4/a+4) * delta n ^ 2 := by
  apply (Q_error n hu hv h).trans
  apply le_of_mul_le_mul_left _ ha
  have he := sq_nonneg (a * √(u+v) - 2 * delta n)
  field_simp
  nlinarith [congrArg (fun x => a^2*x) (sq_sqrt (add_nonneg hu hv))]
end NOF
