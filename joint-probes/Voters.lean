module
public import SparseGame

/-! Voters in the capped game. Estimates are unconditional; in particular
we do not assume a cap is preserved when conditioning on a specific key. -/
@[expose] public section
noncomputable section
namespace JointProbes
open Separate Finset
open scoped Classical
variable {V K X : Type} [Fintype V] {δ : ℝ} {U : ℕ}

theorem prob_nn (p : Law V) (E : V → Prop) : 0 ≤ prob p E := by
  rw [prob_mass]; exact sum_nonneg fun _ _ => p.pos _

def given (p : Law V) (E : V → Prop) (h : 0 < prob p E) : Law V where
  wt v := p.wt v * probe (E v) / prob p E
  pos v := div_nonneg (mul_nonneg (p.pos v) (probe_nn _)) h.le
  total := by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ h.ne'

theorem given_avg (p : Law V) (E : V → Prop) (h : 0 < prob p E) (f : V → ℝ) :
    (given p E h).avg f = p.avg (fun v => probe (E v)*f v) / prob p E := by
  simp only [Law.avg,given,div_mul_eq_mul_div,mul_assoc]
  rw [div_eq_mul_inv, sum_mul]
  simp only [div_eq_mul_inv,mul_assoc]

theorem given_prob (p : Law V) (E : V → Prop) (h : 0 < prob p E) (A : V → Prop) :
    prob (given p E h) A * prob p E = prob p (fun v => E v ∧ A v) := by
  rw [prob,given_avg,div_mul_cancel₀ _ h.ne',prob]
  congr 1; funext v; by_cases a : E v <;> simp [a]

theorem given_support (p : Law V) (E : V → Prop) (h : 0 < prob p E) (v : V)
    (hv : 0 < (given p E h).wt v) : E v := by
  by_contra ne; simp [given,ne] at hv

/-- The bad event is a patch meeting a specified pair's transcript. -/
def crash (D : V → Finset X) (W : V → V → Finset X) (i j k : V) := Touch (W i j) (D k)

private theorem square (p : Law V) (f : V → V → ℝ) :
    p.avg (fun i => p.avg fun j => p.avg fun k => f i j * f i k) =
      p.avg (fun i => (p.avg (f i))^2) := by
  congr 1; funext i
  simp only [Law.scale,pow_two]
  unfold Law.avg; rw [sum_mul]; simp only [mul_assoc]

private theorem rotate (p : Law V) (f : V → V → V → ℝ) :
    p.avg (fun i => p.avg (fun j => p.avg (fun k => f j k i))) =
    p.avg (fun i => p.avg (fun j => p.avg (fun k => f i j k))) := by
  rw [p.swap p (fun i j => p.avg (fun k => f j k i))]
  exact congrArg p.avg (funext fun j => p.swap p (fun i k => f j k i))

private theorem apply3 (p : Law V) {f g : V → V → V → ℝ} (l : ∀ i j k, f i j k ≤ g i j k) :
    p.avg (fun i => p.avg (fun j => p.avg (f i j))) ≤ p.avg (fun i => p.avg (fun j => p.avg (g i j))) :=
  p.mono fun i => p.mono fun j => p.mono (l i j)

theorem second_moment (p : Law V) (f : V → V → ℝ) (key : V → K)
    (D : V → Finset X) (W : V → V → Finset X) (cap : Capped p D δ) (pos : 0 ≤ δ)
    (tiny : (U:ℝ)*δ ≤ 0.000001) (short : ∀ i j, (W i j).card ≤ 3*U)
    (nn : ∀ i j, 0 ≤ f i j) (atoms : ∀ k, prob p (fun i => key i = k) ≤ 0.51)
    (coherent : ∀ i j k, ¬ crash D W i j k → ¬ crash D W j k i → ¬ crash D W k i j →
      1-probe (key j = key i ∧ key k = key i)/4 ≤ f i j*f i k + f j k*f j i + f k i*f k j) :
    0.31 < p.avg (fun i => (p.avg (f i))^2) := by
  let err := fun i j k => probe (crash D W i j k)
  let eq := fun i j k => probe (key j = key i ∧ key k = key i)
  let term := fun i j k => f i j*f i k
  have point (i j k : V) :
      1 ≤ 0.25*eq i j k + (err i j k + err j k i + err k i j) +
        (term i j k + term j k i + term k i j) := by
    have a : 0 ≤ term i j k := mul_nonneg (nn ..) (nn ..)
    have b : 0 ≤ term j k i := mul_nonneg (nn ..) (nn ..)
    have c : 0 ≤ term k i j := mul_nonneg (nn ..) (nn ..)
    have e : 0 ≤ eq i j k := probe_nn _
    have e₁ : 0 ≤ err i j k := probe_nn _
    have e₂ : 0 ≤ err j k i := probe_nn _
    have e₃ : 0 ≤ err k i j := probe_nn _
    by_cases x : crash D W i j k
    · have : err i j k = 1 := yes x; linarith
    by_cases y : crash D W j k i
    · have : err j k i = 1 := yes y; linarith
    by_cases z : crash D W k i j
    · have : err k i j = 1 := yes z; linarith
    have h : 1-eq i j k/4 ≤ term i j k + term j k i + term k i j := coherent i j k x y z
    linarith
  let mean (z : V → V → V → ℝ) := p.avg (fun i => p.avg (fun j => p.avg (z i j)))
  have bad : mean err ≤ 0.000003 := by
    refine (p.mono (g := fun _ => 0.000003) fun i => ?_).trans_eq (p.const _)
    refine (p.mono (g := fun _ => 0.000003) fun j => ?_).trans_eq (p.const _)
    apply (touch_le p (W i j) D (fun x _ => cap x)).trans
    have c : ((W i j).card:ℝ) ≤ 3*U := by exact_mod_cast short i j
    linarith [mul_le_mul_of_nonneg_right c pos]
  have tied : mean eq ≤ 0.51^2 := by
    refine (p.mono (g := fun _ => 0.51^2) fun i => ?_).trans_eq (p.const _)
    let u := fun j => probe (key j = key i)
    have e j k : eq i j k = u j*u k := by
      by_cases c : key j = key i <;> simp [eq,u,c]
    change p.avg (fun j => p.avg (fun k => eq i j k)) ≤ _
    simp only [e,Law.scale]
    have E : p.avg (fun j => u j*p.avg u) = (p.avg u)^2 := by
      rw [pow_two]; unfold Law.avg; rw [sum_mul]; simp only [mul_assoc]
    rw [E]; exact pow_le_pow_left₀ (prob_nn p _) (atoms _) _
  have cyclic (z : V → V → V → ℝ) :
      mean (fun i j k => z i j k + z j k i + z k i j) = 3*mean z := by
    have a : mean (fun i j k => z j k i) = mean z := rotate p z
    have b : mean (fun i j k => z k i j) = mean z := (rotate p (fun i j k => z j k i)).trans a
    unfold mean at *; simp only [Law.add]; linarith
  have c := cyclic err
  have d := cyclic term
  have a : mean term = p.avg (fun i => (p.avg (f i))^2) := square p f
  have e := apply3 p point
  unfold mean at bad tied a c d
  simp only [Law.add,Law.scale,Law.const] at e c d
  linarith

def Strong (p : Law V) (f : V → V → ℝ) (bad : V → V → Prop) (v : V) :=
  0.58 < p.avg (f v) ∧ prob p (bad v) ≤ 0.001

theorem many_strong (p : Law V) (f : V → V → ℝ) (bad : V → V → Prop)
    (pair : ∀ i j, f i j+f j i=1) (nn : ∀ i j, 0 ≤ f i j)
    (moment : 0.31 < p.avg (fun i => (p.avg (f i))^2))
    (conf : p.avg (fun i => prob p (bad i)) ≤ 0.000002) :
    0.04 ≤ prob p (Strong p f bad) := by
  have point (i : V) : (p.avg (f i))^2 ≤ 0.58*p.avg (f i) +
      0.42*probe (Strong p f bad i) + 420*prob p (bad i) := by
    have a : 0 ≤ p.avg (f i) := (p.const 0).symm.le.trans (p.mono (nn i))
    have b : p.avg (f i) ≤ 1 := (p.mono (g := fun _ => 1) (fun j => by linarith [pair i j,nn j i])).trans_eq (p.const 1)
    have c := prob_nn p (bad i)
    have d := probe_nn (Strong p f bad i)
    by_cases l : 0.58 < p.avg (f i)
    · by_cases z : prob p (bad i) ≤ 0.001
      · rw [yes (show Strong p f bad i from ⟨l,z⟩)]; nlinarith
      · nlinarith
    · nlinarith
  have e := p.mono point
  simp only [Law.add,Law.scale,paired p f pair] at e
  unfold prob at *; linarith

def Elite (p : Law V) (f : V → V → ℝ) (S : V → Prop) (v : V) :=
  S v ∧ 0.01 ≤ p.avg (fun r => probe (S r)*f v r)

theorem many_elite (p : Law V) (f : V → V → ℝ) (S : V → Prop)
    (pair : ∀ i j, f i j+f j i=1) (nn : ∀ i j, 0 ≤ f i j) (hs : 0.04 ≤ prob p S) :
    0.01 ≤ prob p (Elite p f S) := by
  have pos : 0 < prob p S := by linarith
  let q := given p S pos
  let E := fun i => 1/4 ≤ q.avg (f i)
  have point (i : V) : q.avg (f i) ≤ 1/4+0.75*probe (E i) := by
    have a : q.avg (f i) ≤ 1 := (q.mono (g := fun _ => 1) (fun j => by linarith [pair i j,nn j i])).trans_eq (q.const 1)
    by_cases e : E i
    · rw [yes e]; linarith
    · rw [no e]; unfold E at e; linarith
  have high : 1/3 ≤ prob q E := by
    have h := q.mono point
    rw [paired q f pair,Law.add,Law.const,Law.scale] at h
    unfold prob; linarith
  have u : 0.01 ≤ prob q E * prob p S := by nlinarith
  rw [show q = given p S pos from rfl,given_prob] at u
  refine u.trans (prob_mono p fun v h => ⟨h.1,?_⟩)
  have e := h.2
  unfold E q at e
  rw [given_avg,le_div_iff₀ pos] at e
  linarith

theorem elite_cap (p : Law V) (D : V → Finset X) (cap : Capped p D δ) (pos : 0 ≤ δ)
    (E : V → Prop) (large : 0.01 ≤ prob p E) :
    Capped (given p E (by linarith)) D (100*δ) := by
  intro x
  apply (mul_le_mul_iff_left₀ (show 0 < prob p E by linarith)).mp
  rw [given_prob]
  exact (prob_mono p (fun _ h => h.2)).trans ((cap x).trans (by nlinarith))

#print axioms second_moment
#print axioms many_strong
#print axioms many_elite
#print axioms elite_cap
end JointProbes
