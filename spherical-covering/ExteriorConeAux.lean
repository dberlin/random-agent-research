module

public import ExteriorCertified

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real SignedTangent ConeTransfer Diagonal MeasureTheory Filter

variable {s : Strip} {n k : ℕ} {K T x t : ℝ} {C B : ℕ → ℝ} {dc db : ℝ}

private lemma ray_bracket (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (f : ℝ → ℝ → ℝ → ℝ) :
    angularM n x * rayAverage n x (fun y => f (rayS n K T x y) (rayY n K x y) (angularZ n x y)) =
      bracket n x (fun z => f (S n K T z) (√K*z.2) z.1) := by
  rw [rayAverage,mul_div_cancel₀ _ (mass_pos_ray hn hx).ne',bracket]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [S,rayS,rayY]
  rw [show √K/(n:ℝ)*(y*angularZ n x y) = √K*y*angularZ n x y/n by ring,← mul_assoc √K]

/-- A constant field shift contributes just one additional moment. -/
lemma shifted_expansion_exact (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (a b : ℕ)
    (h : ℕ → ℝ) (d : ℝ) :
    bracket n x (fun z => z.1^a*z.2^b*(value k h (S n K T z)+d)) =
      expansion n K T x k h a b + d*moment n x (a+b) b := by
  have hm : bracket n x (fun z => z.1^a*z.2^b) = moment n x (a+b) b := by
    unfold bracket moment
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [mul_pow,pow_add]
    ring
  have he := bracket_sub hn hx 1 (-d)
    (f := fun z => z.1^a*z.2^b*value k h (S n K T z)) (g := fun z => z.1^a*z.2^b)
    (by have := value_continuous k h; unfold S; fun_prop) (by fun_prop)
  rw [expansion_exact hn hx,hm] at he
  simpa only [mul_add,mul_comm _ d,one_mul,neg_mul,sub_neg_eq_add] using he

private lemma third_bracket (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (C B : ℕ → ℝ) (dc db : ℝ) :
    bracket n x (fun z => √K*z.2*(value k C (S n K T z)+dc) - (value k B (S n K T z)+db)) =
      Diagonal.third n K T x k C B + √K*dc*moment n x 1 1 - db*moment n x 0 0 := by
  have hc := value_continuous k C
  have hb := value_continuous k B
  have he := bracket_sub hn hx (√K) 1
    (f := fun z => z.1^0*z.2^1*(value k C (S n K T z)+dc))
    (g := fun z => z.1^0*z.2^0*(value k B (S n K T z)+db))
    (by unfold S; fun_prop) (by unfold S; fun_prop)
  rw [shifted_expansion_exact hn hx,shifted_expansion_exact hn hx] at he
  simp only [pow_zero,pow_one,one_mul,← mul_assoc,zero_add] at he
  rw [he,Diagonal.third]
  ring

/-- The third numerator at an arbitrary abscissa, allowing shifts in both polynomials. -/
lemma third_off_diagonal (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (C B : ℕ → ℝ) (dc db : ℝ) :
    angularM n x * rayAverage n x (fun y =>
      rayY n K x y * (value k C (rayS n K T x y)+dc) - (value k B (rayS n K T x y)+db)) =
      Diagonal.third n K T x k C B + √K*dc*moment n x 1 1 - db*moment n x 0 0 :=
  (ray_bracket (K := K) (T := T) hn hx (fun u y _ => y*(value k C u+dc)-(value k B u+db))).trans
    (third_bracket hn hx C B dc db)

/-- Finite numerator for the auxiliary cone test. The last argument is the field value `j T`. -/
def auxNumerator (s : Strip) (n : ℕ) (K T x : ℝ) (k : ℕ) (C B : ℕ → ℝ) (dc db j : ℝ) :=
  Diagonal.third n K T x k C B + √K*dc*moment n x 1 1 +
    s.b.theta*rayV n K T x*(expansion n K T x k C 1 0 + dc*moment n x 1 0) -
    (db+j)*moment n x 0 0

lemma aux_exact (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (φ : Fields)
    (hc : φ.C = fun u => value k C u + dc) (hb : φ.b = fun u => value k B u + db) :
    angularM n x * φ.aux s n K T x = auxNumerator s n K T x k C B dc db (φ.j T) := by
  refine (ray_bracket (K := K) (T := T) hn hx (fun u y z =>
    y*φ.C u - φ.b u + s.b.theta*(rayV n K T x*z*φ.C u) - φ.j T)).trans ?_
  rw [hc,hb]
  have hC := value_continuous k C
  have hB := value_continuous k B
  have he := bracket_sub hn hx 1 (-(s.b.theta*rayV n K T x))
    (f := fun z => √K*z.2*(value k C (S n K T z)+dc) - (value k B (S n K T z)+(db+φ.j T)))
    (g := fun z => z.1^1*z.2^0*(value k C (S n K T z)+dc))
    (by unfold S; fun_prop) (by unfold S; fun_prop)
  rw [third_bracket hn hx,shifted_expansion_exact hn hx] at he
  simp only [pow_one,pow_zero,mul_one,one_mul,Nat.add_zero] at he
  unfold auxNumerator
  refine Eq.trans ?_ (he.trans (by ring))
  apply congrArg (bracket n x)
  funext z
  ring

/-- The exact field used by `C16.Cones`, without a diagonal or feasibility restriction on `T`. -/
theorem corrected_aux_exact (hs : s.Covers n K) (hx : x ∈ band n) :
    let p := (profile hs).complete hs
    let c := centerPrice s n K
    let z := reference n K t
    let φ := Slope.corrected hs p c z
    angularM n x * φ.aux s n K T x =
      auxNumerator s n K T x (degree s) (C16.C s n K) (C16.B s n K) (p.cShift n K c z) 0 (φ.j T) := by
  intro p c z φ
  exact aux_exact (by linarith [hs.1]) hx φ rfl (by simp only [add_zero]; rfl)

end SphericalCovering.AngularLoss.Exterior.C16.Cone
