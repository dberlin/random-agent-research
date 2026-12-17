import RepairCoordinates

/-! Repeated differences propagate a small set of output values from most of a
polynomial support to all of it. No independence assumption on the good points. -/
namespace Repair
open Finset
noncomputable section
open scoped Classical

variable {V U : Type} [AddCommGroup V] [Fintype V] [AddCommGroup U]

theorem double_mass {s t : V → Prop} (h : V) (H : ∀ x, s x → t x ∨ t (x+h)) :
    mass s ≤ 2 * mass t := by
  have he := Equiv.sum_comp (Equiv.addRight h) (fun x => wt (t x))
  unfold mass; rw [two_mul]
  nth_rw 2 [← he]
  rw [← sum_add_distrib]
  apply sum_le_sum; intro x _
  change wt (s x) ≤ wt (t x) + wt (t (x+h))
  have h' := H x
  unfold wt
  split_ifs <;> norm_num
  tauto

/-- The binary minimum distance bound for arbitrary nonzero polynomial functions. -/
theorem support_lower {L : ℕ} {p : V → U} (hp : Deg L p) (x : V) (hx : p x ≠ 0) :
    vol V ≤ (2:ℝ)^L * mass (fun y => p y ≠ 0) := by
  induction L generalizing p with
  | zero =>
    have h (y : V) : p y ≠ 0 := fun hy => hx ((hp x y).trans hy)
    simp [mass,wt,h,vol]
  | succ L ih =>
    by_cases h : ∃ y, p y = 0
    · obtain ⟨y,hy⟩ := h
      have hx' : diff p (y-x) x ≠ 0 := by simpa [diff,hy] using hx
      have he : mass (fun z => diff p (y-x) z ≠ 0) ≤ 2 * mass (fun z => p z ≠ 0) := by
        apply double_mass (y-x); intro z hz
        by_contra! hf; exact hz (by simp [diff,hf.1,hf.2])
      rw [pow_succ,mul_assoc]
      exact (ih (hp _) hx').trans (mul_le_mul_of_nonneg_left he (by positivity))
    · push Not at h
      simp [mass,wt,h,vol]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

def gaps (A B : Finset U) := (A ×ˢ B).image fun z => z.1 - z.2

theorem in_gaps {A B : Finset U} {x y : U} (hx : x ∈ A) (hy : y ∈ B) : x-y ∈ gaps A B :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem gaps_card (A B : Finset U) : (gaps A B).card ≤ A.card * B.card :=
  card_image_le.trans (le_of_eq (card_product _ _))

def expand : ℕ → Finset U → Finset U
  | 0, G => G
  | d+1, G => gaps G (expand d (gaps G G))

def branches : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + 2 * branches d

theorem expansion_bound (d : ℕ) (G : Finset U) : (expand d G).card ≤ G.card ^ branches d := by
  induction d generalizing G with
  | zero => simp [expand,branches]
  | succ d ih =>
    rw [expand,branches,pow_add,pow_one,pow_mul,sq]
    exact (gaps_card _ _).trans (Nat.mul_le_mul_left _
      ((ih _).trans (Nat.pow_le_pow_left (gaps_card G G) _)))

def misses (F : V → U) (p : V → 𝔽) (G : Finset U) := fun x => p x ≠ 0 ∧ F x ∉ G

omit [AddCommGroup U] in
theorem good_value {F : V → U} {p : V → 𝔽} {G : Finset U} {L : ℕ}
    (hp : Deg L p) (x : V) (hx : p x ≠ 0)
    (he : (2:ℝ)^L * mass (misses F p G) < vol V) : ∃ y, p y ≠ 0 ∧ F y ∈ G := by
  by_contra! h
  have eq : misses F p G = fun y => p y ≠ 0 := by
    funext y; exact propext ⟨And.left,fun hy => ⟨hy,h y hy⟩⟩
  rw [eq] at he
  exact he.not_ge (support_lower hp x hx)

/-- Through a fixed support point, recursively pair vertices by a shift. The bad
mass at most doubles while the polynomial controlling the support doubles degree. -/
theorem cube_values {F : V → U} {p : V → 𝔽} {G : Finset U} {L d : ℕ}
    (hf : Deg d F) (hp : Deg L p)
    (he : (2:ℝ)^(2^d * L + d) * mass (misses F p G) < vol V) :
    ∀ x, p x ≠ 0 → F x ∈ expand d G := by
  induction d generalizing F p G L with
  | zero =>
    intro x hx
    obtain ⟨y,_,hy⟩ := good_value hp x hx (F := F) (G := G) (by simpa using he)
    rw [hf x y]; exact hy
  | succ d ih =>
    intro x hx
    have hl : L ≤ 2^(d+1) * L + (d+1) :=
      le_trans (le_mul_of_one_le_left (Nat.zero_le L) (one_le_pow₀ (by decide))) (Nat.le_add_right _ _)
    have hn : 0 ≤ mass (misses F p G) := sum_nonneg fun _ _ => by unfold wt; split <;> norm_num
    obtain ⟨y,hy,hyG⟩ := good_value hp x hx (F := F) (G := G)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hn) he)
    let h := y-x
    let q := fun z => p z * p (h+z)
    have hq : Deg (L+L) q := hp.mul (hp.shift h)
    have hx' : q x ≠ 0 := mul_ne_zero hx (by simpa [h] using hy)
    have hm : mass (misses (diff F h) q (gaps G G)) ≤ 2 * mass (misses F p G) := by
      apply double_mass h
      rintro z ⟨hz,hb⟩
      by_cases hzG : F z ∈ G
      · exact Or.inr ⟨by rw [add_comm]; exact right_ne_zero_of_mul hz,
          fun he' => hb (in_gaps he' hzG)⟩
      · exact Or.inl ⟨left_ne_zero_of_mul hz,hzG⟩
    have hj : (2:ℝ)^(2^d * (L+L) + d) * mass (misses (diff F h) q (gaps G G)) < vol V := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by positivity))
      rw [← mul_assoc, ← pow_succ, show 2^d * (L+L) + d + 1 = 2^(d+1) * L + (d+1) by ring]
      exact he
    have hv := in_gaps hyG (ih (hf h) hq hj x hx')
    simpa [diff,h,expand] using hv

#print axioms cube_values
end
end Repair
