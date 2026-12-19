module
public import Rates
public import Buffer
public import Converse
public import Direct
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace CriticalMemory
noncomputable section
open Filter Real
open scoped Topology Classical

variable (p : Source) {W : ℕ}

def critical : Prop := p.r * log 2 = -(p.a * log p.a + (1-p.a)*log (1-p.a))

theorem centered_iff : mean p (z p) = 0 ↔ critical p := by
  have ha := p.ha
  have hb : 0 < 1 - p.a := sub_pos.mpr p.ha'
  simp [critical, mean, z, fac, mass, wt, Fintype.sum_prod_type,
    log_mul ha.ne' (by norm_num : (2:ℝ) ≠ 0), log_mul hb.ne' (by norm_num : (2:ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Only the first `n` layers of the table are ever consulted. -/
private def extend (n : ℕ) (d : Fin n → Layer (Fin W)) : Machine (Fin W) :=
  fun i => if h : i < n then d ⟨i,h⟩ else (fun _ => false, fun s _ => s)

private lemma restrict_like (T : Machine (Fin W)) (n k : ℕ) (hk : k ≤ n)
    (s t : Fin W) (xs : Word) :
    like p (extend n (fun i => T i.val)) k s t xs = like p T k s t xs := by
  induction k generalizing s t xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have he : extend n (fun i => T i.val) k = T k := dite_eq_left hk
      simp only [like, he, ih (Nat.le_of_succ_le hk)]

theorem minimum (n : ℕ) (s : Fin W) : ∃ T : Machine (Fin W), ∀ U : Machine (Fin W),
    divergence p T n s ≤ divergence p U n s := by
  let : Nonempty (Fin W) := ⟨s⟩
  obtain ⟨d, _, hd⟩ := Finset.exists_min_image Finset.univ
    (fun d : Fin n → Layer (Fin W) => divergence p (extend n d) n s) Finset.univ_nonempty
  refine ⟨extend n d, fun T => (hd (fun i => T i.val) (Finset.mem_univ _)).trans_eq ?_⟩
  exact congrArg (expect p n) (funext fun xs => congrArg log (restrict_like p T n n le_rfl s s xs))

def best (n : ℕ) (s : Fin W) := divergence p (minimum p n s).choose n s

lemma best_le (T : Machine (Fin W)) (n : ℕ) (s : Fin W) :
    best p n s ≤ divergence p T n s := (minimum p n s).choose_spec T

private lemma width (s : Fin W) : 0 ≤ log W := by
  have h : 1 ≤ W := Nat.succ_le_of_lt (Nat.zero_lt_of_lt s.isLt)
  exact log_nonneg (by exact_mod_cast h)

/-- The finite-width optimum is compared with the same walk on both sides. -/
theorem comparison (n : ℕ) (s : Fin W) {u : ℝ} (hu : 0 ≤ u) (hw : 2*u ≤ log W) :
    expect p n (gain p (log W + 2*u) 0) - (u + 2*n*exp (-u)) ≤ best p n s ∧
    best p n s ≤ expect p n (gain p (log W - 2*u) 0) + u + n*exp (-u) := by
  constructor
  · simpa [best] using converse p (minimum p n s).choose n s u hu
  · obtain ⟨T,hT⟩ := direct p n s (sub_nonneg.mpr hw) hu (by linarith)
    exact (best_le p T n s).trans hT

private def cap := ∑ x : Letter, |z p x|

private theorem cap_bound (x : Letter) : |z p x| ≤ cap p :=
  Finset.single_le_sum (fun i _ => abs_nonneg (z p i)) (Finset.mem_univ x)

private theorem cap_nonneg : 0 ≤ cap p := Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma zero_width (n : ℕ) : expect p n (gain p 0 0) ≤ (n:ℝ) * cap p := by
  induction n with
  | zero => simp [expect,gain]
  | succ n ih =>
    calc
      _ ≤ mean p (fun _ => cap p + n * cap p) := by
        rw [expect]; apply mean_mono; intro x
        have hh : clip 0 (0-z p x) = 0 := min_eq_left (le_max_left _ _)
        simp only [gain, hh, expect_add, expect_const, sub_zero]
        exact add_le_add (max_le (cap_nonneg p) ((le_abs_self _).trans (cap_bound p x))) ih
      _ = _ := by rw [mean_const, Nat.cast_succ]; ring

private theorem bounds (hp : critical p) : ∃ c : ℝ, 0 < c ∧ ∀ (n W : ℕ) (s : Fin W),
    Bounds n (log W) (variance p) (cap p + 1) c (best p n s) := by
  have hc := (centered_iff p).mpr hp
  obtain ⟨c,hc',hs⟩ := sqrt_floor p hc
  refine ⟨c,hc',fun n W s => ?_⟩
  have hb := width s
  have hl (u : ℝ) (hu : 0 < u) : expect p n (gain p (log W + 2*u) 0) ≤
      best p n s + (u + 2*n*exp (-u)) := by
    apply sub_le_iff_le_add.mp
    simpa [best] using converse p (minimum p n s).choose n s u hu.le
  constructor
  · have hh := (comparison p n s (le_refl 0) (by simpa using hb)).2
    simp only [mul_zero,sub_zero,add_zero, neg_zero, exp_zero,mul_one] at hh
    have hmono : expect p n (gain p (log W) 0) ≤ expect p n (gain p 0 0) :=
      expect_mono p n (fun xs => gain_antitone p 0 xs hb)
    linarith [zero_width p n]
  · intro h u hh hu hw
    obtain ⟨T,hT⟩ := direct p n s hh.le hu hw
    linarith only [best_le p T n s,hT,expect_gain_le p hc n hh]
  · intro u hu
    apply le_trans _ (hl u hu)
    exact le_expect_gain p hc n (by positivity) (fun x => by linarith [cap_bound p x])
  · intro u hu
    exact (hs n _ (gain_nonneg p _ _) (sum_le_gain p _)).trans (hl u hu)

/-- Uniform over every choice of width, including width one and full history. -/
theorem memory_law (hp : critical p) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℕ) (s : Fin W),
      a * scale n (log W) ≤ best p n s ∧ best p n s ≤ C * scale n (log W) := by
  obtain ⟨c,hc,h⟩ := bounds p hp
  have hv := variance_pos p
  have hK := cap_nonneg p
  obtain ⟨a,ha,hl⟩ := scale_lower hv hc (show 0 ≤ cap p + 1 by positivity)
  refine ⟨a,2*(cap p+1)+2*variance p+10,ha,by positivity,?_⟩
  filter_upwards [hl, eventually_ge_atTop 1] with n hn hn1 W s
  exact ⟨hn _ _ (width s) (h n W s), (h n W s).scale_upper (by exact_mod_cast hn1)
    (width s) hv (by positivity)⟩

/-- Exact leading constant for all divergent subdiffusive memory schedules. -/
theorem leading_constant (hp : critical p) (w : ℕ → ℕ) (s : ∀ n, Fin (w n))
    (hw : Tendsto (fun n => log (w n)) atTop atTop)
    (hs : Tendsto (fun n => log (w n) ^ 2 / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => best p n (s n) * log (w n) / (n:ℝ)) atTop (𝓝 (variance p/2)) := by
  obtain ⟨c,_,h⟩ := bounds p hp
  exact sharp_rate (fun n => h n (w n) (s n)) (by linarith [cap_nonneg p]) hw hs

end
end CriticalMemory
