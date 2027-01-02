module

public import ExteriorConeProjection

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Ops Polynomial

variable {s w : ℕ} {u y : ℂ} {b c : Laurent s w} {p q : Plane} {f g : ℝ → ℝ}

private lemma atX : Plane.atXY u y (Polynomial.C X) = u := by simp [Plane.atXY]
private lemma atY : Plane.atXY u y X = y := by simp [Plane.atXY]

private lemma aligned (hb : 0 < b.den) (hp : Models b.data p) (hu : u ≠ 0)
    {i j d : ℕ} (hi : b.i ≤ i) (hj : b.j ≤ j) (hd : b.den ∣ d) :
    ∃ r, Models (b.align i j d) r ∧ ∀ y : ℂ, y ≠ 0 →
      Plane.atXY u y r = sample b p u y * d * u^i * y^j := by
  refine ⟨_,(hp.shift _ _).scale _,fun y hy => ?_⟩
  have hd' : ((d/b.den : ℕ):ℂ)*b.den = d := by exact_mod_cast Nat.div_mul_cancel hd
  have hb' : (b.den : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : Plane.atXY u y p = sample b p u y * b.den * u^b.i * y^b.j := by
    rw [sample, mul_assoc, mul_assoc, ← mul_assoc (b.den : ℂ),
      div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hb' (pow_ne_zero _ hu)) (pow_ne_zero _ hy))]
  rw [map_mul,map_intCast,Int.cast_natCast,map_mul,map_mul,he,map_pow,map_pow,atX,atY]
  calc
    _ = sample b p u y * (((d/b.den:ℕ):ℂ)*b.den) * u^(i-b.i+b.i) * y^(j-b.j+b.j) := by
      rw [pow_add,pow_add]; ring
    _ = _ := by rw [hd',Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

private lemma added (hb : 0 < b.den) (hc : 0 < c.den) (hp : Models b.data p)
    (hq : Models c.data q) (hu : ‖u‖ = 1) :
    ∃ r, Models (b+c).data r ∧ ∀ y : ℂ, y ≠ 0 →
      sample (b+c) r u y = sample b p u y + sample c q u y := by
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨r,hr,er⟩ := aligned hb hp hu' (le_max_left _ c.i) (le_max_left _ c.j) (Nat.dvd_lcm_left _ c.den)
  obtain ⟨t,ht,et⟩ := aligned hc hq hu' (le_max_right b.i _) (le_max_right b.j _) (Nat.dvd_lcm_right b.den _)
  refine ⟨_,hr.add ht,fun y hy => ?_⟩
  have hd : 0 < (b+c).den := Nat.lcm_pos hb hc
  have hd' : ((b+c).den : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [sample]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero hd' (pow_ne_zero _ hu')) (pow_ne_zero _ hy))).mpr
  rw [map_add,er y hy,et y hy,add_mul]
  simp only [mul_assoc]
  rfl

lemma Scalar.add (h : Scalar u b f) (k : Scalar u c g) (hu : ‖u‖ = 1) :
    Scalar u (b+c) (fun z => f z + g z) := by
  obtain ⟨hb,p,hp,h⟩ := h
  obtain ⟨hc,q,hq,k⟩ := k
  obtain ⟨r,hr,e⟩ := added hb hc hp hq hu
  exact ⟨Nat.lcm_pos hb hc,r,hr,fun z y hy => by rw [e y hy.1,h z y hy,k z y hy,Complex.ofReal_add]⟩

lemma Rep.add (h : Rep u b f) (k : Rep u c g) (hu : ‖u‖ = 1) :
    Rep u (b+c) (fun z => f z + g z) := by
  obtain ⟨hb,p,hp,h⟩ := h
  obtain ⟨hc,q,hq,k⟩ := k
  obtain ⟨r,hr,e⟩ := added hb hc hp hq hu
  refine ⟨Nat.lcm_pos hb hc,r,hr,fun z y hy => ?_⟩
  change _ = f z + g z
  rw [← h z y hy,← k z y hy,project,project,project,e y hy.1,e _ hy.inv.1,
    add_add_add_comm,add_div,Complex.add_re]

private lemma sample_neg : sample (-b) (-p) u y = -sample b p u y := by
  rw [sample,map_neg,neg_div]; rfl

lemma Scalar.neg (h : Scalar u b f) : Scalar u (-b) (fun z => -f z) := by
  obtain ⟨hb,p,hp,h⟩ := h
  exact ⟨hb,_,hp.neg,fun z y hy => by rw [sample_neg,h z y hy,Complex.ofReal_neg]⟩

lemma Rep.neg (h : Rep u b f) : Rep u (-b) (fun z => -f z) := by
  obtain ⟨hb,p,hp,h⟩ := h
  refine ⟨hb,_,hp.neg,fun z y hy => ?_⟩
  change _ = -f z
  rw [← h z y hy,project,project,sample_neg,sample_neg,← neg_add,neg_div,Complex.neg_re]

lemma Scalar.sub (h : Scalar u b f) (k : Scalar u c g) (hu : ‖u‖ = 1) :
    Scalar u (b-c) (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg hu

lemma Rep.sub (h : Rep u b f) (k : Rep u c g) (hu : ‖u‖ = 1) :
    Rep u (b-c) (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg hu

lemma Scalar.rat (u : ℂ) (a : ℤ) {d : ℕ} (hd : 0 < d) :
    Scalar u (rat a d : Laurent s w) (fun _ => (a:ℝ)/d) := by
  refine ⟨hd,_,Models.monomial 0 0 a,fun _ _ _ => ?_⟩
  simp [sample,Laurent.rat]

lemma Scalar.zero (u : ℂ) : Scalar u (0 : Laurent s w) (fun _ => 0) := by
  simpa using! (Scalar.rat (s := s) (w := w) u 0 (d := 1) (by decide))

lemma Scalar.one (u : ℂ) : Scalar u (1 : Laurent s w) (fun _ => 1) := by
  simpa using! (Scalar.rat (s := s) (w := w) u 1 (d := 1) (by decide))

lemma Scalar.zParam (u : ℂ) : Scalar u (affine 0 1 11 4 8 : Laurent s w) (fun z => z) := by
  refine ⟨show 0 < 8 by decide,_,((Models.monomial (0+0) (1+1) 11).add
    (Models.monomial 0 1 4)).add (Models.monomial 0 0 11),fun z y hy => ?_⟩
  have he := hy.2
  have hn := hy.1
  simp only [sample,affine,map_add,map_mul,map_pow,map_intCast,atX,atY]
  norm_num at he ⊢
  field_simp at he ⊢
  linear_combination he

lemma Scalar.tauParam {τ : ℝ} (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ)) :
    Scalar u (affine 1 0 1 2 164 : Laurent s w) (fun _ => τ) := by
  refine ⟨show 0 < 164 by decide,_,((Models.monomial (1+1) (0+0) 1).add
    (Models.monomial 1 0 2)).add (Models.monomial 0 0 1),fun _ y _ => ?_⟩
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  simp only [sample,affine,map_add,map_mul,map_pow,map_intCast,atX,atY]
  norm_num at he ⊢
  field_simp at he ⊢
  linear_combination he

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
