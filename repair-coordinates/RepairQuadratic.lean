import RepairCoordinates

/-! The collision, incidence, common-subspace and certificate argument for quadratics. -/
namespace Repair
open Module LinearMap Finset
noncomputable section
open scoped Classical

variable {V U W X Y : Type}

theorem vol_pos (X : Type) [Fintype X] [Nonempty X] : 0 < vol X := by
  unfold vol; positivity

theorem wt_nn (P : Prop) : 0 ≤ wt P := by unfold wt; split <;> norm_num

theorem wt_mono {P Q : Prop} (h : P → Q) : wt P ≤ wt Q := by
  by_cases hp : P
  · simp [wt,hp,h hp]
  · simpa [wt,hp] using wt_nn Q

theorem Dense.mono [Fintype X] {S T : X → Prop} {a : ℝ} (hs : Dense S a)
    (h : ∀ x, S x → T x) : Dense T a :=
  le_trans hs (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => wt_mono (h x)) (by positivity))

theorem Dense.some [Fintype X] [Nonempty X] {S : X → Prop} {a : ℝ} (hs : Dense S a) :
    ∃ x, S x := by
  by_contra! h
  exact (vol_pos X).not_ge (by simpa [Dense,mass,wt,h] using hs)

theorem weighted_subtype [Fintype X] (P : X → Prop) [Fintype {x // P x}] (f : X → ℝ) :
    ∑ x, wt (P x) * f x = ∑ x : {x // P x}, f x := by
  simp only [wt, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_subtype _ (by simp) _

theorem jensen_row [Fintype X] [Fintype Y] (Z : X → Y → Prop) (c : X → ℕ)
    (rows : ∀ x, mass (Z x) * 2 ^ c x = vol Y) (b : ℝ)
    (h : vol X * vol Y ≤ (2:ℝ)^b * ∑ x, mass (Z x)) :
    ∑ x, ∑ y, wt (Z x y) * ((c x : ℝ) - b) ≤ 0 := by
  have hlog (x : X) : ((c x : ℝ) - b) * Real.log 2 * (2:ℝ)^b ≤ 2 ^ c x - (2:ℝ)^b := by
    have e := Real.log_le_sub_one_of_pos (x := (2:ℝ) ^ c x / (2:ℝ)^b) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow (by norm_num), ← sub_mul] at e
    have z := (le_div_iff₀ (show (0:ℝ) < 2^b by positivity)).mp (le_sub_iff_add_le.mp e)
    linarith
  have ht (x : X) : (∑ y, wt (Z x y) * ((c x : ℝ) - b)) *
      (Real.log 2 * (2:ℝ)^b) ≤ vol Y - (2:ℝ)^b * mass (Z x) := by
    rw [← sum_mul, ← rows x]
    have H := mul_le_mul_of_nonneg_left (hlog x) (show 0 ≤ mass (Z x) from
      sum_nonneg fun _ _ => wt_nn _)
    unfold mass at *; linarith
  have H := sum_le_sum (s := univ) fun x _ => ht x
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at H
  exact nonpos_of_mul_nonpos_left (H.trans (sub_nonpos.mpr h))
    (mul_pos (Real.log_pos (by norm_num)) (by positivity))

theorem cheap_row [Fintype X] [Nonempty X] [Fintype Y] (Z : X → Y → Prop) (c : X → ℕ)
    (t : Y → ℕ) (rows : ∀ x, mass (Z x) * 2 ^ c x = vol Y)
    (cols : ∀ y, mass (fun x => Z x y) * 2 ^ t y = vol X) (a : ℝ)
    (h : vol X * vol Y ≤ (2:ℝ)^(2*a) * ∑ x, mass (Z x)) :
    ∃ x, ∑ y, wt (Z x y) * ((c x : ℝ) + t y - 4*a) ≤ 0 := by
  have h₁ := jensen_row Z c rows _ h
  have h₂ := jensen_row (fun y x => Z x y) t cols (2*a) (by
    unfold mass at *; rw [sum_comm, mul_comm (vol Y)]; exact h)
  rw [sum_comm] at h₂
  have hh := add_le_add h₁ h₂
  rw [← sum_add_distrib, zero_add] at hh
  have hh' : (∑ x, ∑ y, wt (Z x y) * ((c x : ℝ) + t y - 4*a)) ≤ ∑ _ : X, (0:ℝ) := by
    rw [sum_const_zero]
    refine le_trans (le_of_eq ?_) hh
    apply sum_congr rfl; intro x _; rw [← sum_add_distrib]
    apply sum_congr rfl; intro y _; ring
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty hh'
  exact ⟨x,hx⟩

variable [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
  [Module 𝔽 V] [Module 𝔽 U] [Module 𝔽 W]

theorem size_eq [Fintype V] : vol V = 2 ^ dim V := by
  unfold vol; rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]; push_cast; rfl

theorem submass [Fintype V] (L : Submodule 𝔽 V) : mass (fun x => x ∈ L) = vol L := by
  have h := weighted_subtype (fun x => x ∈ L) (fun _ => 1)
  simpa [mass,vol] using h

theorem kernel_size [Fintype V] [FiniteDimensional 𝔽 V] (A : V →ₗ[𝔽] U) :
    mass (fun x => A x = 0) * 2 ^ rk A = vol V := by
  change mass (fun x => x ∈ A.ker) * _ = _
  rw [submass, size_eq, size_eq, mul_comm, ← pow_add, show rk A + dim A.ker = dim V from
    A.finrank_range_add_finrank_ker]

theorem dense_coset [Fintype V] {S : V → Prop} {a : ℝ} (hs : Dense S a) (L : Submodule 𝔽 V) :
    ∃ x : V, Dense (fun u : L => S (x + u)) a := by
  have h : (∑ _ : V, vol L) ≤ ∑ x : V, (2:ℝ)^a * mass (fun u : L => S (x + u)) := by
    unfold mass; rw [← mul_sum, sum_comm]
    have H (u : L) : ∑ x : V, wt (S (x + u)) = mass S :=
      Equiv.sum_comp (Equiv.addRight (u:V)) (fun x => wt (S x))
    simp only [H,sum_const,card_univ,nsmul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left hs (vol_pos L).le
    unfold vol at *; linarith
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨x,hx⟩

theorem dense_kernel [Fintype V] [FiniteDimensional 𝔽 V] {a : ℝ} (L : V →ₗ[𝔽] U)
    (h : Dense (fun x => L x = 0) a) : (rk L : ℝ) ≤ a := by
  have hpos : 0 < mass (fun x => L x = 0) := by
    change 0 < mass (fun x => x ∈ L.ker); rw [submass]; exact vol_pos _
  unfold Dense at h
  rw [← kernel_size L, mul_comm] at h
  have h' := le_of_mul_le_mul_right h hpos
  rw [← Real.rpow_natCast] at h'
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp h'

/-- A linear part for a map whose first differences are constant. -/
def linearize (f : V → U) (h : Deg 1 f) : V →ₗ[𝔽] U where
  toFun x := f x - f 0
  map_add' x y := by
    have e := h y x 0
    simp only [diff, zero_add] at e
    rw [sub_eq_iff_eq_add.mp e]; abel
  map_smul' a x := by
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) a with rfl|rfl <;> simp

omit [Module 𝔽 V] [Module 𝔽 U] in
theorem diff_comm (f : V → U) (u v x : V) : diff (diff f u) v x = diff (diff f v) u x := by
  simp only [diff,add_assoc,add_comm v u]; abel

def polar (f : V → U) (h : Deg 2 f) : V → V →ₗ[𝔽] U := fun u => linearize (diff f u) (h u)

theorem polar_symm (f : V → U) (h : Deg 2 f) (u v : V) : polar f h u v = polar f h v u := by
  simpa only [diff,zero_add,polar,linearize,coe_mk,AddHom.coe_mk] using diff_comm f u v 0

def scalar (f : V → U) (h : Deg 2 f) (y : D U) : Form V :=
  { toFun := fun u => y.comp (polar f h u)
    map_add' := by
      intro u v; ext w
      simp only [LinearMap.add_apply, comp_apply,polar_symm f h (u+v) w,polar_symm f h u w,
        polar_symm f h v w,map_add]
    map_smul' := by
      intro a u; ext w
      simp only [LinearMap.smul_apply, comp_apply,polar_symm f h (a • u) w,polar_symm f h u w,
        map_smul,RingHom.id_apply] }

theorem collision [Fintype V] {S : V → Prop} (f : V → U) (h : Deg 2 f)
    (hs : ∀ x, S x → f x = 0) :
    mass S * mass S ≤ ∑ u, mass (fun x => polar f h u x = 0) := by
  have he : ∑ u, ∑ x, wt (S x ∧ S (x+u)) = mass S * mass S := by
    rw [sum_comm]; unfold mass; rw [sum_mul]
    apply sum_congr rfl; intro x _
    by_cases hx : S x
    · simp only [hx,true_and,show wt True = 1 by simp [wt],one_mul]
      exact Equiv.sum_comp (Equiv.addLeft x) (fun u => wt (S u))
    · simp [hx,wt]
  rw [← he]
  apply sum_le_sum; intro u _
  by_cases h0 : ∃ z, S z ∧ S (z+u)
  · obtain ⟨z,hz,hzu⟩ := h0
    rw [mass, ← Equiv.sum_comp (Equiv.subRight z) (fun x => wt (polar f h u x = 0))]
    apply sum_le_sum; intro x _
    apply wt_mono; rintro ⟨hx,hxu⟩
    change polar f h u (x-z) = 0
    rw [map_sub]; simp [polar,linearize,diff,hs z hz,hs _ hzu,hs x hx,hs _ hxu]
  · push Not at h0
    exact sum_le_sum fun x _ => wt_mono (fun hx => False.elim (h0 x hx.1 hx.2))

variable [Fintype V] [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 U]

theorem compression {S : V → Prop} {a : ℝ} (f : V → U) (h : Deg 2 f)
    (hs : ∀ x, S x → f x = 0) (hd : Dense S a) :
    ∃ (K : Submodule 𝔽 V) (E : Submodule 𝔽 U),
      (dim V : ℝ) - dim K + 2 * dim E ≤ 8*a ∧ ∀ u v : K, polar f h u v ∈ E := by
  let _ : Fintype (D U) := Fintype.ofEquiv (Fin (dim (D U)) → 𝔽)
    (finBasis 𝔽 (D U)).equivFun.toEquiv.symm
  let B := polar f h
  let A := scalar f h
  let Z := fun u y => A y u = 0
  have row (u : V) : mass (Z u) * 2 ^ rk (B u) = vol (D U) := by
    have H := kernel_size (B u).dualMap
    unfold rk dim at H; rw [finrank_range_dualMap_eq_finrank_range] at H
    exact H
  have col (y : D U) : mass (fun x => Z x y) * 2 ^ rk (A y) = vol V := kernel_size (A y)
  have rel (u : V) : mass (fun x => B u x = 0) * vol (D U) = vol V * mass (Z u) := by
    rw [← row u, ← kernel_size (B u)]; ring
  have hc : vol V * vol (D U) ≤ (2:ℝ)^(2*a) * ∑ x, mass (Z x) := by
    apply le_of_mul_le_mul_left _ (vol_pos V)
    have H := mul_le_mul hd hd (vol_pos V).le ((vol_pos V).le.trans hd)
    rw [two_mul, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    calc
      _ = vol V * vol V * vol (D U) := by ring
      _ ≤ (2:ℝ)^a * mass S * (2^a * mass S) * vol (D U) :=
        mul_le_mul_of_nonneg_right H (vol_pos _).le
      _ = (2:ℝ)^a * 2^a * (mass S * mass S * vol (D U)) := by ring
      _ ≤ (2:ℝ)^a * 2^a * ((∑ u, mass (fun x => B u x = 0)) * vol (D U)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (collision _ h hs)
          (vol_pos _).le) (by positivity)
      _ = _ := by rw [sum_mul]; simp_rw [rel]; rw [← mul_sum]; ring
  obtain ⟨x,hx⟩ := cheap_row Z (fun u => rk (B u)) (fun y => rk (A y)) row col a hc
  let E := (B x).range
  let Y := E.dualAnnihilator
  have hz (y : D U) : Z x y ↔ y ∈ Y := by
    change (B x).dualMap y = 0 ↔ y ∈ (B x).range.dualAnnihilator
    rw [← mem_ker, ker_dualMap_eq_dualAnnihilator_range]
  simp_rw [hz] at hx
  rw [weighted_subtype] at hx
  have hx' : ∑ y : Y, ((dim E : ℝ) + rk (A y) - 4*a) ≤ 0 := hx
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hx'
  obtain ⟨K,hK,hv⟩ := common_zero (V := V) (fun y : Y => A y)
    (fun _ _ => rfl) (fun y u v => congrArg (y : D U) (polar_symm f h u v))
  refine ⟨K,E,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (vol_pos Y)
    unfold vol; linarith
  · intro u v
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := E)]
    exact (Submodule.mem_dualCoannihilator _).mpr (fun y hy => hv ⟨y,hy⟩ u v)

omit [Fintype V] [FiniteDimensional 𝔽 V] [Module 𝔽 V] in
def Cert (S : V → Prop) (b : ℝ) :=
  ∃ (k : ℕ) (p : V → 𝔽), (k : ℝ) ≤ b ∧ Deg k p ∧ (∃ x, p x ≠ 0) ∧ ∀ x, p x ≠ 0 → S x

theorem Cert.repairs {n : ℕ} {S : (Fin n → 𝔽) → Prop} {b : ℝ} (h : Cert S b) :
    Repairs S b := by
  obtain ⟨k,p,hk,hp,hne,hs⟩ := h
  obtain ⟨I,hI,he⟩ := repairs_of_deg hp hne
  refine ⟨I,hI.trans hk,fun x => ?_⟩
  obtain ⟨y,hy,he'⟩ := he x
  exact ⟨y,hs y hy,he'⟩

/-- The support lies in `S` and intersects the prescribed set `A`. -/
def MarkedCert (A S : V → Prop) (b : ℝ) :=
  ∃ (k : ℕ) (p : V → 𝔽), (k : ℝ) ≤ b ∧ Deg k p ∧ (∃ x, A x ∧ p x ≠ 0) ∧
    ∀ x, p x ≠ 0 → S x

omit [Fintype V] in
theorem lift_marked_cert {A S : V → Prop} {b : ℝ} {x : V} (L : Submodule 𝔽 V)
    (h : MarkedCert (fun u : L => A (x+u)) (fun u : L => S (x+u)) b) :
    MarkedCert A S (dim V - (dim L : ℝ) + b) := by
  obtain ⟨k,p,hk,hp,⟨u,ha,hu⟩,hs⟩ := h
  obtain ⟨M,hM⟩ := L.exists_isCompl
  let P := L.projectionOnto M hM
  obtain ⟨q,hq,he⟩ := zero_test (deg_linear L.mkQ)
  refine ⟨_,_,?_,(hq.mul (hp.pre P)).shift (-x),⟨x+u,ha,?_⟩,?_⟩
  · have H : (dim (V ⧸ L) : ℝ) + dim L = dim V := by exact_mod_cast L.finrank_quotient_add_finrank
    push_cast; linarith
  · apply mul_ne_zero
    · apply (he _).mpr; rw [neg_add_cancel_left]; exact (Submodule.Quotient.mk_eq_zero L).mpr u.property
    · simpa [P] using hu
  · intro y hy
    have hL := (Submodule.Quotient.mk_eq_zero L).mp ((he _).mp (left_ne_zero_of_mul hy))
    have H := hs (P (-x+y)) (right_ne_zero_of_mul hy)
    simpa [P,Submodule.projectionOnto_apply_of_mem_left hM hL] using H

/-- Choose the origin of the dense coset in `A`; both local tests pass there. -/
theorem marked_quadratic_cert (f : V → U) (hf : Deg 2 f) (A : V → Prop) (a : ℝ)
    (hs : ∀ x, A x → f x = 0) (hd : Dense A a) :
    MarkedCert A (fun x => f x = 0) (9*a) := by
  obtain ⟨K,E,hcost,hvan⟩ := compression f hf hs hd
  obtain ⟨x,hx⟩ := dense_coset hd K
  obtain ⟨z,hz⟩ := hx.some
  let w := x + (z:V)
  let g := fun u : K => f (w + u)
  have hg : Dense (fun u => g u = 0) a := by
    have hx' : Dense (fun u : K => f (x+u) = 0) a := hx.mono fun _ hu => hs _ hu
    have he := Equiv.sum_comp (Equiv.addLeft z) (fun u : K => wt (f (x+u) = 0))
    unfold Dense mass at hx' ⊢
    rw [← he] at hx'
    change vol K ≤ 2^a * ∑ u : K, wt (f (x+↑(z+u)) = 0) at hx'
    simpa only [g,w,Submodule.coe_add,add_assoc] using hx'
  have hA : A (w + ((0 : K) : V)) := by simpa [w] using hz
  have hg0 : g 0 = 0 := hs _ hA
  have hg2 : Deg 2 g := (hf.shift w).pre K.subtype
  have ha : Deg 1 (fun u => E.mkQ (g u)) := by
    intro h u v
    have he (t : K) : E.mkQ (g (t+h)) - E.mkQ (g t) = E.mkQ (diff f h w) := by
      rw [← map_sub, ← sub_eq_zero, ← map_sub]
      apply (Submodule.Quotient.mk_eq_zero E).mpr
      have H := hvan h t
      simpa only [g,Submodule.coe_add,← add_assoc,diff] using
        (show diff (diff f h) t w ∈ E from by
          rw [hf (h:V) (t:V) w 0]; simpa [diff,polar,linearize] using H)
    exact (he u).trans (he v).symm
  let L := linearize _ ha
  have he (u : K) : L u = E.mkQ (g u) := by simp [L,linearize,hg0]
  have hr := dense_kernel L (hg.mono fun u hu => by rw [he,hu,map_zero])
  obtain ⟨p,hp,hp0⟩ := zero_test (deg_linear L.rangeRestrict)
  obtain ⟨T,hT⟩ := E.exists_isCompl
  let P := E.projectionOnto T hT
  obtain ⟨q,hq,hq0⟩ := zero_test (hg2.post P)
  have localCert : MarkedCert (fun u : K => A (w+u)) (fun u => g u = 0) (a + 2 * dim E) := by
    refine ⟨_,_,?_,hp.mul hq,⟨0,hA,mul_ne_zero ((hp0 _).mpr (map_zero _))
      ((hq0 _).mpr (by rw [hg0,map_zero]))⟩,?_⟩
    · unfold rk at hr; push_cast; linarith
    · intro u hu
      have hL : L u = 0 := congrArg Subtype.val ((hp0 _).mp (left_ne_zero_of_mul hu))
      rw [he] at hL
      have hE := (Submodule.Quotient.mk_eq_zero E).mp hL
      have H := (hq0 _).mp (right_ne_zero_of_mul hu)
      unfold P at H; rw [Submodule.projectionOnto_apply_of_mem_left hT hE] at H
      exact congrArg Subtype.val H
  obtain ⟨k,p',hk,rest⟩ := lift_marked_cert (A := A) (S := fun y => f y = 0) (x := w) K localCert
  exact ⟨k,p',by linarith,rest⟩

theorem quadratic_cert (f : V → U) (hf : Deg 2 f) (a : ℝ)
    (hd : Dense (fun x => f x = 0) a) : Cert (fun x => f x = 0) (9*a) := by
  obtain ⟨k,p,hk,hp,⟨x,_,hn⟩,hs⟩ := marked_quadratic_cert f hf _ a (fun _ h => h) hd
  exact ⟨k,p,hk,hp,⟨x,hn⟩,hs⟩

theorem quadratic_repairs {n : ℕ} (f : (Fin n → 𝔽) → U) (hf : Deg 2 f) (a : ℝ)
    (hd : Dense (fun x => f x = 0) a) : Repairs (fun x => f x = 0) (9*a) :=
  (quadratic_cert f hf a hd).repairs

#print axioms marked_quadratic_cert
#print axioms quadratic_repairs
end
end Repair
