import Octet

/-! A linear support bound for tests given by a parity and one product.
The directions within and between masks need not be independent. -/
namespace AffineCoverRank.Quarter
open Finset Octet
noncomputable section
variable {d : ℕ}

private def shifts (u v : Cube d) : Fin 4 → Cube d := ![0, u, v, u + v]

private def packet (h : Cube d → ℝ) (u v s : Cube d) (b : ZMod 2) : Four :=
  fun j => sgn b * walsh h (s + shifts u v j)

def mask (u v t : Cube d) (b : ZMod 2) (x : Cube d) : ℝ :=
  if dot t x + b = (dot u x + 1) * (dot v x + 1) then 1 else 0

private lemma multiplier (u v t : Cube d) (b : ZMod 2) (x : Cube d) (j : Fin 4) :
    2 * mask u v t b x * chi (shifts u v j) x = chi (shifts u v j) x -
      sgn b * chi t x * ((∑ i, chi (shifts u v i) x) / 2 - chi (shifts u v j) x) := by
  let L := fun a c : ZMod 2 => (1 + sgn a + sgn c + sgn a * sgn c) / 2
  have prod : (∑ i, chi (shifts u v i) x) = 2 * L (dot u x) (dot v x) := by
    simp [shifts, Fin.sum_univ_succ,chi_zero_left,chi_add_left]
    unfold L chi
    ring
  have fix : L (dot u x) (dot v x) * chi (shifts u v j) x = L (dot u x) (dot v x) := by
    fin_cases j <;> simp [shifts,chi_zero_left,chi_add_left] <;>
      rcases zmod2_cases (dot u x) with hu|hu <;> rcases zmod2_cases (dot v x) with hv|hv <;>
      norm_num [L,chi,hu,hv,sgn]
  have coef : 2 * mask u v t b x = 1 - sgn b * chi t x * (L (dot u x) (dot v x) - 1) := by
    rcases zmod2_cases (dot u x) with hu|hu <;> rcases zmod2_cases (dot v x) with hv|hv <;>
      rcases zmod2_cases (dot t x) with ht|ht <;> rcases zmod2_cases b with rfl|rfl <;>
      norm_num [mask,L,chi,hu,hv,ht,sgn,show (1:ZMod 2) + 1 = 0 by decide]
  rw [prod,coef]
  linear_combination -sgn b * chi t x * fix

private lemma packet_eq (h : Cube d → ℝ) (u v t s : Cube d) (b c : ZMod 2) :
    packet h u v s c - reflect4 (packet h u v (s+t) (c+b)) =
      fun j => 2 * packet (h * mask u v t b) u v s c j := by
  funext j
  simp only [packet,reflect4,Pi.sub_apply,walsh,Pi.mul_apply,sgn_add]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 4))), sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [chi_add_left]
  have e := multiplier u v t b x j
  simp_rw [← mul_sum]
  linear_combination -sgn c * h x * chi s x * e

private lemma sum_count (h : Cube d → ℝ) (u v t : Cube d) (b : ZMod 2) {r : ℝ} (hr : r ≠ 0) :
    (∑ s, count (fun j => r * packet h u v (s+t) b j)) = 4 * sp h := by
  have hb : sgn b ≠ 0 := by unfold sgn; split <;> norm_num
  unfold count
  rw [sum_comm]
  calc
    _ = ∑ _ : Fin 4, (sp h : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [packet, mul_ne_zero_iff, Ne, hr, hb, not_false_eq_true, true_and, add_assoc]
      refine (Equiv.sum_comp (Equiv.addRight (t + shifts u v i))
        (fun a => if walsh h a ≠ 0 then (1 : ℝ) else 0)).trans ?_
      rw [← sum_filter]; simp [sp,wsupp]
    _ = _ := by simp

private lemma rounded_eq (h : Cube d → ℝ) (u v t s : Cube d) (b c : ZMod 2) :
    signs (packet h u v s c) - reflect4 (signs (packet h u v (s+t) (c+b))) =
      fun j => (2 / 2^d) * packet (flatLabel h * mask u v t b) u v s c j := by
  have e (a : Cube d) (p : ZMod 2) (i : Fin 4) :
      packet (flatLabel h) u v a p i = 2^d * signs (packet h u v a p) i := by
    unfold packet signs
    rw [walsh_flatLabel]
    rcases zmod2_cases p with rfl|rfl <;> simp [sgn,Real.sign_neg]
  funext j
  have f := congrFun (packet_eq (flatLabel h) u v t s b c) j
  simp only [Pi.sub_apply,reflect4,e,← mul_sum] at f ⊢
  field_simp
  linarith

private lemma sum_mass (h : Cube d → ℝ) (u v t : Cube d) (b : ZMod 2) (r : ℝ) :
    (∑ s, mass (fun j => r * packet h u v (s+t) b j)) = 4 * r^2 * (2^d * ∑ x, h x ^ 2) := by
  unfold mass
  rw [sum_comm]
  calc
    _ = ∑ _ : Fin 4, r^2 * (2^d * ∑ x, h x ^ 2) := by
      refine sum_congr rfl fun i _ => ?_
      have pe : ∑ s, walsh h s ^ 2 = 2^d * ∑ x, h x ^ 2 := by
        simpa only [walsh,chi_comm] using parseval h
      simp only [packet,mul_pow,show sgn b ^ 2 = 1 by rw [sq,sgn_mul_self],one_mul,add_assoc,← mul_sum]
      rw [← pe]
      exact congrArg (r^2 * ·) (Equiv.sum_comp (Equiv.addRight (t + shifts u v i)) (fun a => walsh h a ^ 2))
    _ = _ := by simp; ring

/-- Mean square leakage of the rounded label through one physical test. -/
theorem single (h : Cube d → ℝ) (u v t : Cube d) (b : ZMod 2) :
    ∑ x, mask u v t b x * flatLabel h x ^ 2 ≤ 2^d * (sp h / 4 + (sp (h * mask u v t b) : ℝ)) := by
  let V := mask u v t b
  have hh (s : Cube d) := charge (packet h u v (s+0) 0) (packet h u v (s+t) b)
  have htwo (s : Cube d) (g : Cube d → ℝ) :
      packet g u v (s+t) b - reflect4 (packet g u v (s+0) 0) =
        fun j => 2 * packet (g * V) u v (s+t) b j := by
    simpa only [add_assoc,add_self_cube,CharTwo.add_self_eq_zero,V] using packet_eq g u v t (s+t) b b
  have hfirst (s : Cube d) :
      packet h u v (s+0) 0 - reflect4 (packet h u v (s+t) b) =
        fun j => 2 * packet (h * V) u v (s+0) 0 j := by
    simpa [V] using packet_eq h u v t s b 0
  have hleft (s : Cube d) :
      signs (packet h u v (s+0) 0) - reflect4 (signs (packet h u v (s+t) b)) =
        fun j => (2/2^d) * packet (flatLabel h * V) u v (s+0) 0 j := by
    simpa [V] using rounded_eq h u v t s b 0
  have hright (s : Cube d) :
      signs (packet h u v (s+t) b) - reflect4 (signs (packet h u v (s+0) 0)) =
        fun j => (2/2^d) * packet (flatLabel h * V) u v (s+t) b j := by
    simpa only [add_assoc,add_self_cube,CharTwo.add_self_eq_zero,V] using rounded_eq h u v t (s+t) b b
  have total := sum_le_sum (s := univ) fun s _ => hh s
  simp_rw [hleft,hright,hfirst,htwo] at total
  have plain (a : Cube d) (c : ZMod 2) : (∑ s, count (packet h u v (s+a) c)) = 4 * sp h := by
    simpa only [one_mul] using sum_count h u v a c one_ne_zero
  simp only [sum_add_distrib,← mul_sum,plain,sum_count _ _ _ _ _ (show (2:ℝ) ≠ 0 by norm_num),sum_mass] at total
  have sqV (x : Cube d) : (flatLabel h * V) x ^ 2 = mask u v t b x * flatLabel h x ^ 2 := by
    simp only [Pi.mul_apply,V,mask]; split <;> ring
  simp_rw [sqV] at total
  unfold V at total
  field_simp at total
  linarith

variable {ι : Type*} [Fintype ι]

/-- The quarter threshold does not involve the number of masks or the dimension
of their joint scope. -/
theorem mean (h : Cube d → ℝ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (V : ι → Cube d → ℝ) (hv : ∀ i, ∃ u v t b, V i = mask u v t b)
    (γ : ℝ) (cover : ∀ x, γ ≤ ∑ i, p i * V i x) :
    (γ - 1/4) * sp h ≤ ∑ i, p i * sp (h * V i) := by
  have key : (2:ℝ)^d * (γ * sp h) ≤ (2:ℝ)^d * (sp h / 4 + ∑ i, p i * sp (h * V i)) := by
    calc
      _ = ∑ x, γ * flatLabel h x ^ 2 := by rw [← mul_sum,flatLabel_energy]; ring
      _ ≤ ∑ x, (∑ i, p i * V i x) * flatLabel h x ^ 2 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cover x) (sq_nonneg _)
      _ = ∑ i, p i * ∑ x, V i x * flatLabel h x ^ 2 := by
        simp_rw [sum_mul,mul_assoc,mul_sum]; rw [sum_comm]
      _ ≤ ∑ i, p i * (2^d * (sp h / 4 + (sp (h * V i) : ℝ))) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        obtain ⟨u,v,t,b,e⟩ := hv i
        rw [e]; exact single h u v t b
      _ = _ := by
        simp_rw [mul_left_comm (p _) ((2:ℝ)^d),← mul_sum,mul_add,sum_add_distrib,← sum_mul,hp1,one_mul]
        rw [mul_add]
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

/-- Even weight is counted on the eight answers, not after pulling back. -/
def evenTable (f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) : Prop :=
  (∑ x, ∑ y, ∑ z, f x y z) = 0

private lemma quadratic (f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (hf : evenTable f) :
    ∃ a b c p q r k : ZMod 2, ∀ x y z,
      f x y z = k + a*x + b*y + c*z + p*x*y + q*x*z + r*y*z := by
  have two (g : ZMod 2 → ZMod 2) : ∑ i, g i = g 0 + g 1 := by
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide, sum_pair (by decide)]
  unfold evenTable at hf
  simp_rw [two] at hf
  refine ⟨f 1 0 0 - f 0 0 0, f 0 1 0 - f 0 0 0, f 0 0 1 - f 0 0 0,
    f 1 1 0 - f 1 0 0 - f 0 1 0 + f 0 0 0, f 1 0 1 - f 1 0 0 - f 0 0 1 + f 0 0 0,
    f 0 1 1 - f 0 1 0 - f 0 0 1 + f 0 0 0, f 0 0 0, ?_⟩
  intro x y z
  rcases zmod2_cases x with rfl|rfl <;> rcases zmod2_cases y with rfl|rfl <;>
    rcases zmod2_cases z with rfl|rfl <;> try ring1
  have h (w : ZMod 2) : w + w = 0 := by revert w; decide
  linear_combination hf - h (f 0 0 0) - h (f 1 1 0) - h (f 1 0 1) - h (f 0 1 1)

private lemma scale (p : ZMod 2) (u x : Cube d) : dot (p • u) x = p * dot u x := by
  simp [dot,mul_sum,mul_assoc]

/-- Construct the parity-plus-product representation, including constant,
literal and two-bit masks. The original three readings may be dependent. -/
theorem normal (f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (hf : evenTable f)
    (X Y Z : Cube d) :
    ∃ u v t b, (fun s => if f (dot X s) (dot Y s) (dot Z s) = 1 then (1:ℝ) else 0) =
      mask u v t b := by
  obtain ⟨a,b,c,p,q,r,k,e⟩ := quadratic f hf
  have factor : ∃ U V L : Cube d, ∀ s, p*dot X s*dot Y s + q*dot X s*dot Z s +
      r*dot Y s*dot Z s = dot U s * dot V s + dot L s := by
    rcases zmod2_cases p with hp|hp
    · refine ⟨q • X + r • Y, Z, 0, fun s => ?_⟩
      rw [dot_add_left, scale, scale, show dot 0 s = 0 by simp [dot], hp]; ring
    · refine ⟨X + r • Z, Y + q • Z, (r*q) • Z, fun s => ?_⟩
      simp only [dot_add_left,scale,hp]
      have h : ∀ w : ZMod 2, w*w+w = 0 := by decide
      linear_combination -r*q * h (dot Z s)
  obtain ⟨U,V,L,h⟩ := factor
  refine ⟨U,V,a • X + b • Y + c • Z + L + U + V,k,?_⟩
  funext s
  have iden : f (dot X s) (dot Y s) (dot Z s) =
      k + a*dot X s + b*dot Y s + c*dot Z s + (dot U s*dot V s + dot L s) := by
    rw [e,← h]; ring
  have logic : ∀ w u v : ZMod 2, w + u*v = 1 ↔ w + u + v = (u+1)*(v+1) := by decide
  unfold mask
  simp only [dot_add_left,scale]
  rw [iden, show k + a*dot X s + b*dot Y s + c*dot Z s + (dot U s*dot V s + dot L s) =
    (a*dot X s + b*dot Y s + c*dot Z s + dot L s + k) + dot U s*dot V s by ring]
  simp only [logic, show a*dot X s + b*dot Y s + c*dot Z s + dot L s + k + dot U s + dot V s =
      a*dot X s + b*dot Y s + c*dot Z s + dot L s + dot U s + dot V s + k by ring]

theorem even_three (h : Cube d → ℝ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (V : ι → Cube d → ℝ) (hv : ∀ i, ∃ X Y Z f, evenTable f ∧
      V i = fun s => if f (dot X s) (dot Y s) (dot Z s) = 1 then (1:ℝ) else 0)
    (γ : ℝ) (cover : ∀ x, γ ≤ ∑ i, p i * V i x) :
    (γ - 1/4) * sp h ≤ ∑ i, p i * sp (h * V i) := by
  apply mean h p hp hp1 V _ γ cover
  intro i
  obtain ⟨X,Y,Z,f,hf,e⟩ := hv i
  rw [e]
  exact normal f hf X Y Z

end
end AffineCoverRank.Quarter
