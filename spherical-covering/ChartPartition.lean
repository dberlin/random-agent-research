module

public import ChartCertified
public import ComparisonInputs

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartPartition
open Real Set ChartMesh

/-! The verifier clips the first and last chart, then accepts an interval
or checks both children. No bound is extrapolated past a checked cell. -/

variable {n i j : ℕ} {a b r K : ℝ}

def edge (n i : ℕ) : ℝ := (1000+(4*(i:ℝ)-2)*((n:ℝ)-1))/1000

def start (n : ℕ) : ℝ := highStart n

def stop (n : ℕ) : ℝ := (exteriorCut n : ℝ)*n/1000

theorem brackets (hn : 101 ≤ n) (hn' : n ≤ 365) :
    edge n 12 ≤ start n ∧ stop n ≤ edge n 86 := by
  have h₁ : 101 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ) ≤ 365 := by exact_mod_cast hn'
  have hl : 18 ≤ highStart n := by unfold highStart; split_ifs <;> omega
  have hu : exteriorCut n ≤ 340 := by unfold exteriorCut; split_ifs <;> omega
  have h₃ : (18:ℝ) ≤ highStart n := by exact_mod_cast hl
  have h₄ : (exteriorCut n:ℝ) ≤ 340 := by exact_mod_cast hu
  unfold edge start stop
  constructor
  · push_cast; linarith
  · push_cast; nlinarith only [h₁,mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg n)]

/-- A shared endpoint may be owned by either of the adjacent panels. -/
lemma locate (hij : i < j) (hl : edge n i ≤ K) (hr : K ≤ edge n j) :
    ∃ k ∈ Ico i j, K ∈ Icc (edge n k) (edge n (k+1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases le_total (edge n j) K with h|h
    · exact ⟨j,⟨by omega,by omega⟩,h,hr⟩
    by_cases hij' : i = j
    · subst i; exact ⟨j,⟨le_rfl,by omega⟩,hl,hr⟩
    obtain ⟨k,hk,he⟩ := ih (by omega) h
    exact ⟨k,⟨hk.1,hk.2.trans (by omega)⟩,he⟩

inductive Checked (n : ℕ) : ℝ → ℝ → Prop where
  | whole {l u : ℝ} (c : Cell n) (left : c.d.k-|c.d.w| ≤ l) (right : u ≤ c.d.k+|c.d.w|) :
      Checked n l u
  | split {l m u : ℝ} : Checked n l m → Checked n m u → Checked n l u

theorem Checked.inputs (hc : Checked n a b) (hn : 46 ≤ n) (hupp : n ≤ 365)
    (hk : capParameter n r ∈ Icc a b) :
    ChartAssembly.Inputs n r := by
  induction hc with
  | whole c hl hu =>
    have he : |capParameter n r-c.d.k| ≤ |c.d.w| := by
      rw [abs_le]; constructor <;> linarith only [hl,hu,hk.1,hk.2]
    by_cases hw : c.d.w = 0
    · rw [hw,abs_zero,abs_nonpos_iff,sub_eq_zero] at he
      exact c.inputs hn hupp (z := 0) (by norm_num) (by rw [mul_zero,add_zero]; exact he)
    apply c.inputs hn hupp (z := (capParameter n r-c.d.k)/c.d.w)
    · rw [abs_div,div_le_one (abs_pos.mpr hw)]; exact he
    · rw [mul_div_cancel₀ _ hw,add_sub_cancel]
  | @split l m u _ _ left right =>
    rcases le_total (capParameter n r) m with h|h
    · exact left ⟨hk.1,h⟩
    · exact right ⟨h,hk.2⟩

def Table (n : ℕ) : Prop :=
  ∀ i ∈ Ico 12 86, let l := max (start n) (edge n i)
                   let u := min (stop n) (edge n (i+1))
                   l < u → Checked n l u

/-- Discard zero-width clips only when the requested interval has
positive length. At either endpoint choose the adjacent nonempty cell. -/
theorem Table.inputs (T : Table n) (hn : 101 ≤ n) (hn' : n ≤ 365)
    (hl : (highStart n:ℝ) ≤ capParameter n r)
    (hu : 1000*capParameter n r ≤ (exteriorCut n:ℝ)*n) : ChartAssembly.Inputs n r := by
  let K := capParameter n r
  have hr : K ≤ stop n := (le_div_iff₀ (by norm_num : (0:ℝ) < 1000)).mpr (by unfold K; linarith)
  have hs : start n ≤ K := hl
  obtain ⟨h₀,h₁⟩ := brackets hn hn'
  have mono (i : ℕ) : edge n i < edge n (i+1) := by
    have h : 101 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold edge; push_cast; linarith
  have hlt : start n < stop n := by
    have hlo : 300 ≤ exteriorCut n := by unfold exteriorCut; split_ifs <;> omega
    have hlo' : (300:ℝ) ≤ exteriorCut n := by exact_mod_cast hlo
    have he := mul_le_mul_of_nonneg_right hlo' (Nat.cast_nonneg (α := ℝ) n)
    by_cases hn₀ : n < 181
    · have h : 101 ≤ (n:ℝ) := by exact_mod_cast hn
      simp only [start,highStart,ite_eq_left hn₀,stop]
      push_cast
      linarith
    · have h : 181 ≤ (n:ℝ) := by exact_mod_cast le_of_not_gt hn₀
      unfold start stop highStart
      split_ifs <;> push_cast <;> linarith
  have use (i : ℕ) (hi : i ∈ Ico 12 86) (hx : K ∈ Icc (edge n i) (edge n (i+1)))
      (ha : edge n i < stop n) (hb : start n < edge n (i+1)) : ChartAssembly.Inputs n r := by
    exact (T i hi (max_lt (lt_min hlt hb) (lt_min ha (mono i)))).inputs (by omega) hn'
      ⟨max_le hs hx.1,le_min hr hx.2⟩
  obtain ⟨i,hi,hx⟩ := locate (by decide : 12 < 86) (h₀.trans hs) (hr.trans h₁)
  rcases (hx.1.trans hr).eq_or_lt with h|ha
  · have hj : 12 < i := lt_of_le_of_ne hi.1 (by rintro rfl; linarith)
    have he := mono (i-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at he
    apply use (i-1) ⟨by omega,by have := hi.2; omega⟩
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
      exact ⟨he.le.trans hx.1,hr.trans h.ge⟩
    · exact he.trans_eq h
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i),h]; exact hlt
  rcases (hs.trans hx.2).eq_or_lt with h|hb
  · have hj : i+1 < 86 := lt_of_le_of_ne hi.2 (by intro e; rw [e] at h; linarith)
    exact use (i+1) ⟨by have := hi.1; omega,hj⟩
      ⟨h.ge.trans hs,hx.2.trans (mono _).le⟩ (h.symm.trans_lt hlt) (h.trans_lt (mono _))
  exact use i hi hx ha hb

/-- Unlike the pointwise calculations in the smaller dimensions, the
shared table is supplied once per dimension, independently of the cap. -/
def Tests (n : ℕ) (r : ℝ) : Prop :=
  if n ≤ 100 then ChartAssembly.Inputs n r else Table n

theorem Tests.inputs (s : Tests n r) (hr : ChartRange n (capParameter n r)) :
    ChartAssembly.Inputs n r := by
  unfold Tests at s
  split at s
  · exact s
  rcases hr with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨hn,hn',hl,hu⟩
  · omega
  · omega
  · omega
  exact s.inputs hn hn' hl hu

end SphericalCovering.ChartPartition
