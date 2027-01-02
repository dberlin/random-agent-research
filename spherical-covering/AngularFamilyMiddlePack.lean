module

public import AngularFamilyMiddle

/-! Pack the parameter powers into signed digits **before** either Bernstein
transform. There are no absolute values until both transforms are complete.
An input check and two row bounds rule out carries in the output digits;
intermediate products need not themselves have small digits. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid.Pack
open Finset IntegerMatrix

def half : ℤ := 2^767
def base : ℤ := 2*half

def merge : List ℤ → List ℤ → List ℤ
  | [], q => q.map (base * ·)
  | p, [] => p
  | a::p, b::q => (a + base*b) :: merge p q

def combine : Plane → Plane → Plane
  | [], q => q.map (merge [])
  | p, [] => p
  | a::p, b::q => merge a b :: combine p q

def pack : Powers → Plane
  | [] => []
  | p::ps => combine p (pack ps)

def digit (x : ℤ) := (x+half)%base-half
def rest (x : ℤ) := (x+half)/base

def mass : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, x => |digit x| + mass n (rest x)

def low : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, x => digit x - mass n (rest x)

def small (p : Powers) : Bool :=
  p.all fun m => m.all fun r => r.all fun v => decide (|v| ≤ 2^96)

def bounded (u : List ℤ) (m : ℕ) := u.all fun a => decide (|a| ≤ (m:ℤ))

def safe (R X : Basis) (dr dx : ℕ) :=
  R.rows.all (bounded · R.den) && X.rows.all (bounded · X.den) &&
    decide (((dx+1:ℕ):ℤ)*(X.den*((dr+1:ℕ):ℤ)*(R.den*2^96)) < half)

def cell (u x : List ℤ) (p : Plane) : ℤ := dot x (left u p)

noncomputable def value (u x : List ℤ) (p : Powers) (z : ℝ) : ℝ :=
  ∑ l ∈ range p.length, z^l * cell u x (p[l]?.getD [])

private lemma at_merge (p q : List ℤ) (j : ℕ) :
    (merge p q)[j]?.getD 0 = p[j]?.getD 0 + base*q[j]?.getD 0 := by
  induction p generalizing q j with
  | nil => rw [merge,List.getElem?_map]; cases q[j]? <;> simp
  | cons a p ih =>
    cases q with
    | nil => simp [merge]
    | cons b q => cases j with
      | zero => rfl
      | succ j => exact ih q j

private lemma at_combine (p q : Plane) (i j : ℕ) :
    ((combine p q)[i]?.getD [])[j]?.getD 0 =
      (p[i]?.getD [])[j]?.getD 0 + base*(q[i]?.getD [])[j]?.getD 0 := by
  induction p generalizing q i with
  | nil => rw [combine,List.getElem?_map]; cases q[i]? <;> simp [at_merge]
  | cons a p ih =>
    cases q with
    | nil => simp [combine]
    | cons b q => cases i with
      | zero => exact at_merge a b j
      | succ i => exact ih q i

lemma cell_pack (u x : List ℤ) (p : Plane) (ps : Powers) :
    cell u x (pack (p::ps)) = cell u x p + base * cell u x (pack ps) := by
  simp only [cell,pack,dot_eq,left_eq,at_combine,mul_add,sum_add_distrib,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

variable {u x : List ℤ} {p : Powers} {R X : Basis} {dr dx : ℕ}

private lemma abs_at {m : ℕ} (h : bounded u m) (j : ℕ) : |u[j]?.getD 0| ≤ (m:ℤ) := by
  cases he : u[j]? with
  | none => simp
  | some a => exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_of_getElem? he))

private lemma small_at {a : Plane} (h : small (a::p)) (i j : ℕ) :
    |(a[i]?.getD [])[j]?.getD 0| ≤ (2:ℤ)^96 := by
  have h₁ := List.all_eq_true.mp h a (by simp)
  cases he : a[i]? with
  | none => simp
  | some r =>
    have h₂ := List.all_eq_true.mp h₁ r (List.mem_of_getElem? he)
    rw [Option.getD_some]
    cases hf : r[j]? with
    | none => simp
    | some v => exact of_decide_eq_true (List.all_eq_true.mp h₂ v (List.mem_of_getElem? hf))

private lemma abs_sum {m : ℕ} {f : ℕ → ℤ} {a : ℤ} (h : ∀ i, |f i| ≤ a) :
    |∑ i ∈ range m, f i| ≤ (m:ℤ)*a := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

private lemma cell_bound {a : Plane} (hs : safe R X dr dx) (hp : small (a::p))
    (hu : u ∈ R.rows) (hx : x ∈ X.rows) (hur : u.length = dr+1) (hxr : x.length = dx+1) :
    |cell u x a| < half := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at hs
  have h₁ := List.all_eq_true.mp hs.1.1 u hu
  have h₂ := List.all_eq_true.mp hs.1.2 x hx
  apply lt_of_le_of_lt _ hs.2
  rw [← hur,← hxr,cell,dot_eq,mul_assoc (X.den:ℤ)]
  apply abs_sum
  intro j
  rw [abs_mul,left_eq]
  refine mul_le_mul (abs_at h₂ j) (abs_sum ?_) (abs_nonneg _) (by positivity)
  intro i
  rw [abs_mul]
  exact mul_le_mul (abs_at h₁ i) (small_at hp i j) (abs_nonneg _) (by positivity)

private lemma split {a b : ℤ} (ha : |a| < half) :
    digit (a+base*b) = a ∧ rest (a+base*b) = b := by
  have ht : 0 ≤ a+half := by linarith only [(abs_lt.mp ha).1]
  have ht' : a+half < base := by rw [base]; linarith only [(abs_lt.mp ha).2]
  have hb : base ≠ 0 := ne_of_gt (ht.trans_lt ht')
  rw [digit,rest,add_right_comm a,Int.add_mul_emod_self_left,Int.emod_eq_of_lt ht ht',
    add_sub_cancel_right,Int.add_mul_ediv_left _ _ hb,Int.ediv_eq_zero_of_lt ht ht',zero_add]
  exact ⟨rfl,rfl⟩

private lemma value_cons (a : Plane) (p : Powers) (z : ℝ) :
    value u x (a::p) z = cell u x a + z*value u x p z := by
  rw [value,List.length_cons,sum_range_succ',value,mul_sum,add_comm]
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,one_mul,
    pow_succ',mul_assoc]

/-- All possible signed parameter values at a control are enclosed by a
single pair of integer tests. Only the constant D digit keeps its sign. -/
theorem bounds (hs : safe R X dr dx) (hp : small p)
    (hu : u ∈ R.rows) (hx : x ∈ X.rows) (hur : u.length = dr+1) (hxr : x.length = dx+1)
    {z : ℝ} (hz : |z| ≤ 1) :
    (low p.length (cell u x (pack p)) : ℝ) ≤ value u x p z ∧
      |value u x p z| ≤ (mass p.length (cell u x (pack p)) : ℝ) := by
  induction p with
  | nil => simp [value,low,mass]
  | cons a p ih =>
    have h := cell_bound hs hp hu hx hur hxr
    have hp' : small p := by
      simp only [small,List.all_cons,Bool.and_eq_true] at hp
      exact hp.2
    have hi := (ih hp').2
    obtain ⟨hd,hr⟩ := split (b := cell u x (pack p)) h
    have he : |z * value u x p z| ≤ (mass p.length (cell u x (pack p)):ℝ) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hi
    rw [value_cons,List.length_cons,cell_pack,low,mass,hd,hr,Int.cast_sub,Int.cast_add,Int.cast_abs]
    exact ⟨by linarith only [(abs_le.mp he).1],(abs_add_le _ _).trans (add_le_add le_rfl he)⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid.Pack
