module
public import Channel

@[expose] public section

/-! The random signs are used to select a deterministic tree, not to randomize
    the channel at transmission time. -/
namespace CountErasure
noncomputable section

/-- Independent uniform flips at all internal nodes. -/
def draw : ℕ → (Tree → ℝ) → ℝ
  | 0, f => f .leaf
  | n+1, f => draw n fun l => draw n fun r =>
      (1/2) * (f (.node false l r) + f (.node true l r))

lemma draw_const (n : ℕ) (x : ℝ) : draw n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [draw, show (1:ℝ)/2*(x+x) = x by ring, ih, ih]

lemma draw_add (n : ℕ) (f g : Tree → ℝ) :
    draw n (fun t => f t + g t) = draw n f + draw n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [draw]
    rw [← ih]
    congr 1; funext
    rw [← ih]
    congr 1; funext; ring

lemma draw_mul (n : ℕ) (c : ℝ) (f : Tree → ℝ) :
    draw n (fun t => c * f t) = c * draw n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draw]
    rw [← ih]
    congr 1; funext
    rw [← ih]
    congr 1; funext; ring

lemma draw_right (n : ℕ) (c : ℝ) (f : Tree → ℝ) :
    draw n (fun t => f t * c) = draw n f * c := by
  simp_rw [mul_comm _ c, draw_mul]

lemma select_tree (n : ℕ) (f : Tree → ℝ) : ∃ T, Depth n T ∧ f T ≤ draw n f := by
  induction n generalizing f with
  | zero => exact ⟨.leaf, trivial, le_rfl⟩
  | succ n ih =>
    rw [draw]
    obtain ⟨l, hl, el⟩ := ih fun l => draw n fun r =>
      (1/2) * (f (.node false l r) + f (.node true l r))
    obtain ⟨r, hr, er⟩ := ih fun r => (1/2) * (f (.node false l r) + f (.node true l r))
    have H := er.trans el
    rcases le_total (f (.node false l r)) (f (.node true l r)) with h|h
    · exact ⟨.node false l r, ⟨hl,hr⟩, by linarith⟩
    · exact ⟨.node true l r, ⟨hl,hr⟩, by linarith⟩

lemma commute (p : ℝ) (m n : ℕ) (F : Tree → Word → ℝ) :
    draw n (fun T => avg p m (F T)) = avg p m (fun w => draw n fun T => F T w) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [avg, avg_add, avg_mul, draw_add, draw_mul]
    rw [ih (fun T w => F T (none :: w)), ih (fun T w => F T (some false :: w)),
      ih (fun T w => F T (some true :: w))]

/-- Given a fixed observation, the two children use independent sign tables. -/
private lemma powers (n : ℕ) (F : Tree → ℝ) (h : draw n F = 1) (a b : ℝ) :
    draw n (fun l => draw n (fun r => (a*F l+b*F r)^2)) =
        (a^2+b^2)*draw n (fun t => F t^2)+2*a*b ∧
    draw n (fun l => draw n (fun r => (a*F l+b*F r)^3)) =
        (a^3+b^3)*draw n (fun t => F t^3)+3*a*b*(a+b)*draw n (fun t => F t^2) := by
  have h2 (x y : ℝ) : (a*x+b*y)^2 = a^2*x^2 + b^2*y^2 + 2*a*b*x*y := by ring
  have h3 (x y : ℝ) : (a*x+b*y)^3 = a^3*x^3 + b^3*y^3 +
      3*a^2*b*x^2*y + 3*a*b^2*x*y^2 := by ring
  simp only [h2,h3,draw_const,draw_add,draw_mul,draw_right,h]
  constructor <;> ring

private lemma unbiased (a b : ℝ) (hab : a+b=1) (n : ℕ) (w : Word) :
    draw n (fun T => likelihood a b T w) = 1 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => simp [draw, likelihood, draw_const]; norm_num
    | cons y w =>
      have h := ih w
      rcases y with _|(_|_) <;>
        simp [draw, likelihood, draw_const, draw_mul, draw_add, h] <;> linarith

def moment (p a b : ℝ) (n j : ℕ) :=
  avg p n (fun w => draw n fun T => likelihood a b T w ^ j)

private lemma recurrence (p a b : ℝ) (hab : a+b=1) (n : ℕ) :
    moment p a b (n+1) 2 = (2-p)*(a^2+b^2)*moment p a b n 2 + 2*p*a*b ∧
    moment p a b (n+1) 3 = (4-3*p)*(a^3+b^3)*moment p a b n 3 + 3*p*a*b*moment p a b n 2 := by
  let F := fun w T => likelihood a b T w
  have head (j : ℕ) (w : Word) :
      (p * draw (n+1) (fun T => likelihood a b T (none :: w)^j) +
        (1-p)/2 * (draw (n+1) (fun T => likelihood a b T (some false :: w)^j) +
                   draw (n+1) (fun T => likelihood a b T (some true :: w)^j))) =
      p * draw n (fun l => draw n (fun r => (a * F w l + b * F w r)^j)) +
        (1-p)/2*((2*a)^j+(2*b)^j)*draw n (fun T => F w T ^ j) := by
    simp only [draw, likelihood, F, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      draw_const, draw_add, draw_mul, mul_pow]
    ring
  have two (w : Word) := (powers n (F w) (unbiased a b hab n w) a b).1
  have three (w : Word) := (powers n (F w) (unbiased a b hab n w) a b).2
  unfold moment
  simp only [avg, head, two, three, hab, avg_add, avg_mul, avg_const, F]
  constructor <;> ring

/-- The strict inequalities are on one-letter probabilities only. -/
theorem history_upper {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hp : 0 < p) (hu : p < 1) (h₂ : (2-p)*(a^2+b^2)<1)
    (h₃ : (4-3*p)*(a^3+b^3)<1) :
    ∃ C : ℝ, ∀ n, ∃ T, Depth n T ∧ cubic p a b n T ≤ C := by
  let C₂ := 1 + 2*p*a*b/(1-(2-p)*(a^2+b^2))
  let C₃ := 1 + 3*p*a*b*C₂/(1-(4-3*p)*(a^3+b^3))
  have he₂ : 0 < 1-(2-p)*(a^2+b^2) := by linarith
  have he₃ : 0 < 1-(4-3*p)*(a^3+b^3) := by linarith
  have hC₂ : 1 ≤ C₂ := le_add_of_nonneg_right (by positivity)
  have hC₂' : 0 < C₂ := by linarith
  have hC₃ : 1 ≤ C₃ := le_add_of_nonneg_right (by positivity)
  have bd (n : ℕ) : moment p a b n 2 ≤ C₂ ∧ moment p a b n 3 ≤ C₃ := by
    induction n with
    | zero => simpa [moment, avg, draw, likelihood] using And.intro hC₂ hC₃
    | succ n ih =>
      obtain ⟨e₂,e₃⟩ := recurrence p a b hab n
      rw [e₂,e₃]
      constructor
      · have hpos : 0 < 2-p := by linarith
        have ht := mul_le_mul_of_nonneg_left ih.1
          (show 0 ≤ (2-p)*(a^2+b^2) by positivity)
        have he : (C₂-1)*(1-(2-p)*(a^2+b^2)) = 2*p*a*b := by
          dsimp [C₂]; rw [add_sub_cancel_left, div_mul_cancel₀ _ he₂.ne']
        linarith
      · have hpos : 0 < 4-3*p := by linarith
        have ht := mul_le_mul_of_nonneg_left ih.2
          (show 0 ≤ (4-3*p)*(a^3+b^3) by positivity)
        have hs := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 3*p*a*b by positivity)
        have he : (C₃-1)*(1-(4-3*p)*(a^3+b^3)) = 3*p*a*b*C₂ := by
          dsimp [C₃]; rw [add_sub_cancel_left, div_mul_cancel₀ _ he₃.ne']
        linarith
  refine ⟨C₃, fun n => ?_⟩
  obtain ⟨T,hT,et⟩ := select_tree n (fun T => cubic p a b n T)
  unfold cubic at et
  rw [commute p n n (fun T w => likelihood a b T w ^ 3)] at et
  exact ⟨T,hT,et.trans (bd n).2⟩

end
end CountErasure
