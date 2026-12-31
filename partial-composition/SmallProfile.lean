module

public import SmallPatch
public import SmallRounding
public import UnboundedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Round

lemma apart {t : ℝ} (h : 4/9 ≤ |t|) : 1/12 ≤ |(3*t-1)/4| := by
  rcases le_abs.mp h with ht | ht
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

/-- A single pair of schedule constants, independent of arities and
    precision, works on and off the exterior region. -/
theorem schedule : ∃ B K : ℕ, ∀ (j : ℕ) (t g : ℝ), |t| ≤ 1 → (g = 1 ∨ g = 2 ∧ 4/9 ≤ |t|) →
    |smooth (votes B K j) t - H t| * g^(4^(j+1) : ℕ) ≤ Smooth.err j := by
  obtain ⟨C,hc,h⟩ := flat 6
  obtain ⟨B,hb⟩ := budget hc
  obtain ⟨K,hk⟩ := exists_ready
  refine ⟨B,K,fun j t g ht hg => ?_⟩
  have ht' : |3*t| ≤ 3 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have hp := splice_bound hc h hb hk j ht' (g:=g)
    (hg.imp_right fun u => ⟨u.1,apart u.2⟩)
  have hn := splice_bound hc h hb hk j (show |-(3*t)| ≤ 3 by rwa [abs_neg]) (g:=g) (by
    rcases hg with e | ⟨e,a⟩
    · exact Or.inl e
    · exact Or.inr ⟨e,by rw [← mul_neg]; exact apart (by rwa [abs_neg])⟩)
  have pos : 0 ≤ g := by rcases hg with rfl | ⟨rfl,_⟩ <;> norm_num
  have eq (u v w x y : ℝ) : u+v-w-(u+x-y) = (v-x)-(w-y) := by ring
  rw [smooth,H,eq]
  refine (mul_le_mul_of_nonneg_right (abs_sub ..) (pow_nonneg pos _)).trans ?_
  rw [add_mul]
  linarith only [hp,hn]

lemma widen {v : ℝ} (h : |v| ≤ 1) {w : Bool} (hit : 1/3 ≤ sgn w * v) :
    4/9 ≤ |cubic v| ∧ H (cubic v) = sgn w := by
  have h' : 4/9 ≤ sgn w * cubic v := by
    have b : sgn w * v ≤ 1 := (le_abs_self _).trans (by rw [abs_mul,abs_sgn,one_mul]; exact h)
    have a := Unbounded.cubic_mono (by norm_num) hit b
    have e : cubic (sgn w * v) = sgn w * cubic v := by
      cases w <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul]
      exact odd 1 v
    rw [e] at a
    exact (by norm_num [cubic] : (4:ℝ)/9 ≤ cubic (1/3)).trans a
  constructor
  · simpa only [abs_mul,abs_sgn,one_mul] using h'.trans (le_abs_self _)
  · cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at h' ⊢
    · rw [← neg_eq_iff_eq_neg,← Hodd]; exact outside (by linarith)
    · exact outside (by linarith)

variable {I J Ω : Type} {x : J → Ω → ℝ} {d l : ℕ} {F : Field Ω I}

/-- Uniformly bounded real approximation to the multilinear extension
    on rounded inputs, exponentially closer on any prescribed set of
    points where every coordinate has absolute value at least 4/9. -/
theorem profile : ∃ C : ℕ, 0 < C ∧ ∀ {I J Ω : Type} {x : J → Ω → ℝ} {d l : ℕ} {F : Field Ω I},
    Form x d 0 F → (∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ 1) →
    ∀ (r : I → Ω → ℝ), (∀ i, Deg x l (r i)) → (∀ i z, |r i z| ≤ 1) →
    ∀ (g : Ω → ℝ), (∀ z, g z = 1 ∨ g z = 2 ∧ ∀ i, 4/9 ≤ |r i z|) → ∀ m : ℕ,
    ∃ p, Deg x ((9*d+m)*(C*l)) p ∧
      ∀ z, ‖F z (fun i => H (r i z))-(p z:ℂ)‖ * g z ^ m ≤ 1/32 := by
  obtain ⟨B,K,h⟩ := schedule
  refine ⟨3^6+32*4^B+K,by positivity,?_⟩
  intro I J Ω x d l F f unit r D b g hg m
  exact rounding f unit (A:=fun j i z => smooth (votes B K j) (r i z))
    (fun j i => smooth_degree (D i) B K j) (fun _ _ => range_H _)
    (fun j i z => h j _ _ (b i z) ((hg z).imp_right fun t => ⟨t.1,t.2 i⟩))
    (fun z => by rcases hg z with e | ⟨e,_⟩ <;> linarith) m

end PartialComposition.SmallError
