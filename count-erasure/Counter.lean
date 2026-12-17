module
public import Drift

@[expose] public section

/-! Three copies sharing the same observation. The potential pays for paths
which meet and are then forced to use the same flip. -/
namespace CountErasure
noncomputable section

abbrev Cube := Bool → Bool → Bool → ℝ

def wt (d : ℝ) (x : Bool) := if x then b d else a d

def pick (d : ℝ) (f : Bool → ℝ) := a d * f false + b d * f true

def erased (d : ℝ) (F : Cube) :=
  pick d fun x => pick d fun y => pick d fun z => F x y z

def revealed (d : ℝ) (s t u : Bool) (F : Cube) :=
  4 * (wt d s * wt d t * wt d u * F s t u +
       wt d (!s) * wt d (!t) * wt d (!u) * F (!s) (!t) (!u))

def step (p d : ℝ) (s t u : Bool) (F : Cube) :=
  p * erased d F + (1-p) * revealed d s t u F

lemma step_mono {p d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 < d) (hu : d < 1)
    (s t u : Bool) {F G : Cube} (hFG : ∀ x y z, F x y z ≤ G x y z) :
    step p d s t u F ≤ step p d s t u G := by
  have ha : 0 < a d := by unfold a; positivity
  have hb : 0 < b d := by unfold b; positivity
  have hw : ∀ x, 0 < wt d x := by intro x; unfold wt; split <;> assumption
  have hw₃ (x y z : Bool) := (mul_pos (mul_pos (hw x) (hw y)) (hw z)).le
  simp only [step, erased, pick, revealed]
  gcongr <;> first | apply hFG | apply hw₃

lemma step_scale (p d : ℝ) (s t u : Bool) (F : Cube) (c : ℝ) :
    step p d s t u (fun x y z => c * F x y z) = c * step p d s t u F := by
  unfold step erased pick revealed; ring

def J (p d : ℝ) (f : Rule) (n t i j k : ℕ) :=
  avg p n fun w => likelihood (a d) (b d) (counter f t i n) w *
    likelihood (a d) (b d) (counter f t j n) w * likelihood (a d) (b d) (counter f t k n) w

lemma J_succ (p d : ℝ) (f : Rule) (n t i j k : ℕ) :
    J p d f (n+1) t i j k = step p d (f t i) (f t j) (f t k) (fun x y z =>
      J p d f n (t+1) (i+x.toNat) (j+y.toNat) (k+z.toNat)) := by
  let L := fun i w => likelihood (a d) (b d) (counter f (t+1) i n) w
  have zero (i : ℕ) (w : Word) : likelihood (a d) (b d) (counter f t i (n+1)) (some false :: w) =
      2*wt d (f t i)*L (i+(f t i).toNat) w := by
    simp only [counter, likelihood]; cases f t i <;> rfl
  have one (i : ℕ) (w : Word) : likelihood (a d) (b d) (counter f t i (n+1)) (some true :: w) =
      2*wt d (!(f t i))*L (i+(!(f t i)).toNat) w := by
    simp only [counter, likelihood]; cases f t i <;> rfl
  let F : Word → Cube := fun w x y z => L (i+x.toNat) w * L (j+y.toNat) w * L (k+z.toNat) w
  trans avg p n (fun w => step p d (f t i) (f t j) (f t k) (F w))
  · unfold J
    rw [avg]
    congr 1; funext w
    simp only [zero, one]
    simp only [step, erased, pick, revealed, F, L, counter, likelihood,
      Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    ring
  · simp only [step, erased, pick, revealed, avg_add, avg_mul, F, L, J]

def gap (i j k : ℕ) := 3 * max i (max j k) - (i+j+k)

def ratio (r : ℝ) (up : Bool → Bool → Bool → Bool) : Cube :=
  fun x y z => r^(3*(up x y z).toNat) / r^(x.toNat+y.toNat+z.toNat)

def topOne (_ _ z : Bool) := z
def topTwo (_ y z : Bool) := y || z
def topAll (x y z : Bool) := x || y || z

theorem gap_step {i j k : ℕ} {r : ℝ} (hr : 0 < r) (up : Bool → Bool → Bool → Bool)
    (H : ∀ x y z : Bool, max (i+x.toNat) (max (j+y.toNat) (k+z.toNat)) =
      max i (max j k) + (up x y z).toNat) (x y z : Bool) :
    r^gap (i+x.toNat) (j+y.toNat) (k+z.toNat) = r^gap i j k * ratio r up x y z := by
  unfold ratio
  rw [← mul_div_assoc, eq_div_iff (by positivity), ← pow_add, ← pow_add]
  congr 1
  unfold gap
  have := H x y z
  omega

private theorem live_one {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    1 ≤ erased d (ratio (h d) topOne) := by
  obtain ⟨hr, _⟩ := h_bounds hd hu
  have ha : 0 < a d := by unfold a; positivity
  have hb : 0 < b d := by unfold b; positivity
  have e : erased d (ratio (h d) topOne) = 1 +
      a d*b d*(1-h d)^2*(a d*h d*(h d+2)+b d*(2*h d+1))/h d^2 := by
    simp only [erased, pick, ratio, topOne, Bool.toNat_true, Bool.toNat_false]
    unfold a b; norm_num; field_simp; ring
  rw [e]; exact le_add_of_nonneg_right (by positivity)

private theorem live_two {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    1 - loss d ≤ erased d (ratio (h d) topTwo) := by
  obtain ⟨hr, _⟩ := h_bounds hd hu
  have ha : 0 < a d := by unfold a; positivity
  have hb : 0 < b d := by unfold b; positivity
  have e : erased d (ratio (h d) topTwo) = 1 - loss d +
      a d^2*b d*(1-h d)^2*(1/h d+2) := by
    simp only [erased, pick, ratio, topTwo, Bool.or_false, Bool.false_or, Bool.true_or,
      Bool.toNat_true, Bool.toNat_false]
    unfold loss a b; norm_num; field_simp; ring
  rw [e]; exact le_add_of_nonneg_right (by positivity)

private theorem live_all {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    erased d (ratio (h d) topAll) = 1 - loss d * (1+a d*h d) := by
  obtain ⟨hr, _⟩ := h_bounds hd hu
  simp only [erased, pick, ratio, topAll, Bool.or_false, Bool.false_or, Bool.true_or,
    Bool.toNat_true, Bool.toNat_false]
  unfold loss a b; norm_num; field_simp; ring

set_option maxHeartbeats 1000000 in
private theorem frozen {d : ℝ} (hd : 0 < d) (hu : d < 1) (s t u : Bool) :
    revealed d s t u (ratio (h d) topOne) =
      1 + (if s = t then if t = u then equalGain d else highGain d else lowGain d) ∧
    revealed d s t t (ratio (h d) topTwo) =
      1 + (if s = t then equalGain d else lowGain d) ∧
    revealed d s s s (ratio (h d) topAll) = 1 + equalGain d := by
  obtain ⟨hr, _⟩ := h_bounds hd hu
  cases s <;> cases t <;> cases u <;>
    norm_num [revealed, wt, ratio, topOne, topTwo, topAll, equalGain, highGain, lowGain, a, b] <;>
    (repeat' apply And.intro) <;> field_simp <;> ring

/-- The bound is stated for all three relative orders of the top tie. -/
theorem one_step {p d : ℝ} (hd : 0 < d) (hu : d < 1) (hp : 0 < p)
    (hp' : p*(2+d) ≤ 3*d) : ∃ g : ℝ, 1 < g ∧ ∀ s t u : Bool,
      g ≤ step p d s t u (ratio (h d) topOne) ∧
      g ≤ step p d s t t (ratio (h d) topTwo) ∧
      g ≤ step p d s s s (ratio (h d) topAll) := by
  obtain ⟨g,hg,h₁,h₂,h₃⟩ := common_factor hd hu hp'
  refine ⟨g,hg,fun s t u => ?_⟩
  have hl : 0 < loss d := by
    have := (h_bounds hd hu).2; unfold loss a b; positivity
  have hl' : 0 < p*loss d*(a d*h d) := by
    have := (h_bounds hd hu).1; unfold a; positivity
  obtain ⟨e₁,e₂,e₃⟩ := frozen hd hu s t u
  unfold step
  rw [e₁,e₂,e₃,live_all hd hu]
  have H₁ := mul_le_mul_of_nonneg_left (live_one hd hu) hp.le
  have H₂ := mul_le_mul_of_nonneg_left (live_two hd hu) hp.le
  have H₃ := mul_pos hp hl
  constructor
  · split_ifs <;> linarith
  constructor
  · split_ifs <;> linarith
  · linarith

private theorem unsort (P : ℕ → ℕ → ℕ → Prop)
    (swap : ∀ i j k, P i j k → P j i k) (rot : ∀ i j k, P i j k → P k i j)
    (sorted : ∀ i j k, i ≤ j → j ≤ k → P i j k) (i j k : ℕ) : P i j k := by
  rcases le_total i j with h|h
  · rcases le_total j k with h'|h'
    · exact sorted _ _ _ h h'
    rcases le_total i k with g|g
    · exact rot _ _ _ (rot _ _ _ (swap _ _ _ (sorted _ _ _ g h')))
    · exact rot _ _ _ (rot _ _ _ (sorted _ _ _ g h))
  · rcases le_total i k with h'|h'
    · exact swap _ _ _ (sorted _ _ _ h h')
    rcases le_total j k with g|g
    · exact rot _ _ _ (sorted _ _ _ g h')
    · exact swap _ _ _ (rot _ _ _ (rot _ _ _ (sorted _ _ _ g h)))

theorem counter_lower {p d : ℝ} (hd : 0 < d) (hu : d < 1) (hp : 0 < p)
    (hp' : p*(2+d) ≤ 3*d) : ∃ g : ℝ, 1 < g ∧ ∀ n f,
      g^n ≤ cubic p (a d) (b d) n (counter f 0 0 n) := by
  obtain ⟨g,hg,H⟩ := one_step hd hu hp hp'
  have hg0 : 0 < g := by linarith
  obtain ⟨hr,hr'⟩ := h_bounds hd hu
  refine ⟨g,hg,fun n f => ?_⟩
  have main (n t i j k : ℕ) : g^n * h d ^ gap i j k ≤ J p d f n t i j k := by
    induction n generalizing t i j k with
    | zero =>
      simp only [pow_zero, one_mul, J, avg, counter, likelihood, mul_one]
      exact pow_le_one₀ hr.le hr'.le
    | succ n ih =>
      refine unsort (fun i j k => g^(n+1)*h d^gap i j k ≤ J p d f (n+1) t i j k) ?_ ?_ ?_ i j k
      · intro i j k h₀
        rwa [show gap j i k = gap i j k by unfold gap; omega,
          show J p d f (n+1) t j i k = J p d f (n+1) t i j k by
            unfold J; congr 1; funext; ring]
      · intro i j k h₀
        rwa [show gap k i j = gap i j k by unfold gap; omega,
          show J p d f (n+1) t k i j = J p d f (n+1) t i j k by
            unfold J; congr 1; funext; ring]
      intro i j k hij hjk
      have useRatio (up : Bool → Bool → Bool → Bool)
          (hm : ∀ x y z : Bool, max (i+x.toNat) (max (j+y.toNat) (k+z.toNat)) =
            max i (max j k) + (up x y z).toNat)
          (hs : g ≤ step p d (f t i) (f t j) (f t k) (ratio (h d) up)) :
          g^(n+1)*h d^gap i j k ≤ J p d f (n+1) t i j k := by
        rw [J_succ, pow_succ, mul_right_comm]
        refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
        rw [← step_scale]
        apply step_mono hp.le (by nlinarith) hd hu
        intro x y z
        rw [mul_assoc, ← gap_step hr up hm]
        exact ih _ _ _ _
      rcases hjk.eq_or_lt with rfl|hlt
      · rcases hij.eq_or_lt with rfl|hlt'
        · apply useRatio topAll _ (H _ false false).2.2
          intro x y z; cases x <;> cases y <;> cases z <;> simp [topAll]
        · apply useRatio topTwo _ (H _ _ false).2.1
          intro x y z; cases x <;> cases y <;> cases z <;> simp [topTwo] <;> omega
      · apply useRatio topOne _ (H _ _ _).1
        intro x y z; cases x <;> cases y <;> cases z <;> simp [topOne] <;> omega
  simpa [gap,J,cubic,pow_succ] using main n 0 0 0 0

end
end CountErasure
