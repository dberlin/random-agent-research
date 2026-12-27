module
public import SudanCircuit
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Sudan.Ceiling
variable {V : Type}

def dnf (T : Finset (Finset V)) (x : Finset V) := ∃ A ∈ T, A ⊆ x

def term (A : Finset V) (x : Finset V) := hit (A ⊆ x)
def value (T : Finset (Finset V)) (x : Finset V) := hit (dnf T x)

abbrev Mono := fun φ : Op => φ = min ∨ φ = max

theorem keep {n : ℕ} {T : Set (Signal V)} (h : Trace V Mono n T) : sources V ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | step _ _ _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem conjunction {n : ℕ} {T : Set (Signal V)} (h : Trace V Mono n T) (A : Finset V) :
    ∃ U, Trace V Mono (n+A.card) U ∧ T ⊆ U ∧ term A ∈ U := by
  induction A using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.add_zero]
    exact ⟨T,h,Set.Subset.rfl,keep h (.inl ⟨1,by funext x; simp [term]⟩)⟩
  | @insert i A hi ih =>
    obtain ⟨U,t,sub,u⟩ := ih
    have a : (fun x : Finset V => hit (i ∈ x)) ∈ U := keep t (.inr ⟨i,rfl⟩)
    rw [card_insert_of_notMem hi,← Nat.add_assoc]
    refine ⟨_,.step t a u min (.inl rfl) (fun a b => min_le_min a b),
      sub.trans (Set.subset_insert _ _),Set.mem_insert_iff.mpr (.inl ?_)⟩
    funext x
    by_cases m : i ∈ x <;> by_cases q : A ⊆ x <;> simp [term,hit,insert_subset_iff,m,q]

theorem circuit [Fintype V] (T : Finset (Finset V)) :
    ∃ n : ℕ, n ≤ T.card*(Fintype.card V+1) ∧ BoolCircuit n (value T) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,Nat.zero_le _,_,.start,.inl ⟨0,by funext x; simp [value,dnf]⟩⟩
  | @insert A T ha ih =>
    obtain ⟨n,le,U,t,u⟩ := ih
    obtain ⟨W,w,s,a⟩ := conjunction t A
    refine ⟨n+A.card+1,?_,_,.step w a (s u) max (.inr rfl) (fun a b => max_le_max a b),
      Set.mem_insert_iff.mpr (.inl ?_)⟩
    · rw [card_insert_of_notMem ha,Nat.succ_mul]
      have := card_le_univ A; omega
    · funext x
      have e : dnf (insert A T) x ↔ A ⊆ x ∨ dnf T x := by simp [dnf]
      by_cases m : A ⊆ x <;> by_cases q : dnf T x <;> simp [term,value,hit,e,m,q]

variable [Fintype V]

theorem count (D : Finset (Finset V)) (m : ℕ) (small : ∀ A ∈ D, A.card ≤ m) :
    D.card ≤ (Fintype.card V + 1)^m := by
  let decode (f : Fin m → Option V) : Finset V := univ.filter fun v => ∃ i, f i = some v
  have sub : D ⊆ univ.image decode := by
    intro A ha
    let e := Fintype.equivFin A
    have le : Fintype.card A ≤ m := by simpa using small A ha
    let f : Fin m → Option V := fun i =>
      if h : i.val < Fintype.card A then some (e.symm ⟨i.val,h⟩).val else none
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    ext v
    simp only [decode,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      unfold f at hi
      split at hi
      next => rw [← Option.some.inj hi]; exact Subtype.property _
      next => contradiction
    · intro hv
      let j := e ⟨v,hv⟩
      refine ⟨j.castLE le,?_⟩
      change (if h : j.val < Fintype.card A then some (e.symm ⟨j.val,h⟩).val else none) = _
      rw [dite_eq_left j.isLt]; simp [j]
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem mean (X : Law (Finset V)) (q : ℝ) (hq : ∀ v, X.pr (fun x => v ∈ x) ≤ q) :
    X.E (fun x => (x.card:ℝ)) ≤ Fintype.card V * q := by
  have e (x : Finset V) : (x.card:ℝ) = ∑ i : V, hit (i ∈ x) := by
    have eq (i : V) : hit (i ∈ x) = if i ∈ x then 1 else 0 := by
      by_cases h : i ∈ x <;> simp [h]
    simp_rw [eq]; rw [← sum_filter]; simp
  simp_rw [e]
  rw [X.sum univ (fun i x => hit (i ∈ x))]
  exact (sum_le_sum (fun i _ => hq i)).trans_eq (by simp)

theorem enough (X : Law (Finset V)) (q : ℝ) (hq : ∀ v, X.pr (fun x => v ∈ x) ≤ q) :
    1/2 ≤ X.pr (fun x => x.card ≤ ⌊2*Fintype.card V*q⌋₊) := by
  let m := ⌊2*Fintype.card V*q⌋₊
  have r : ((m:ℝ)+1)*X.pr (fun x => ¬x.card ≤ m) ≤ Fintype.card V*q := by
    refine le_trans ?_ (mean X q hq)
    rw [Law.pr,← X.scale]
    apply X.mono
    intro x
    by_cases h : x.card ≤ m
    · rw [hit_false (not_not.mpr h),mul_zero]; positivity
    · rw [hit_true h,mul_one]; exact_mod_cast Nat.lt_of_not_ge h
  have g : 2*(Fintype.card V:ℝ)*q < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have c := X.pr_compl (fun x => x.card ≤ m)
  change 1/2 ≤ X.pr (fun x => x.card ≤ m)
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Since all width-m monotone DNFs are monotone Boolean circuits (and
thus real circuits), it suffices to exclude even just the DNF separators. -/
def Excludes (X Y : Law (Finset V)) (S : ℝ) : Prop :=
  ∀ T : Finset (Finset V), 1/2 ≤ X.pr (dnf T) → 3/4 ≤ Y.pr (fun x => ¬dnf T x) →
    S ≤ (T.card:ℝ)*(Fintype.card V+1)

theorem separator {X Y : Law (Finset V)} {S q : ℝ} {P : Finset V → Prop}
    (mono : Monotone P) (yes : X.pr P = 1) (no : 3/4 ≤ Y.pr (fun x => ¬P x))
    (hq : ∀ v, X.pr (fun x => v ∈ x) ≤ q) (exclude : Excludes X Y S) :
    ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ) ≤ 2*Fintype.card V*q ∧ S ≤ ((Fintype.card V:ℝ)+1)^(m+1) := by
  let m := ⌊2*Fintype.card V*q⌋₊
  let D := univ.filter fun x : Finset V => P x ∧ x.card ≤ m
  have a : 1/2 ≤ X.pr (dnf D) := by
    have c : X.pr (fun x => x.card ≤ m) ≤ X.pr (dnf D) + X.pr (fun x => ¬P x) := by
      apply X.pr_or
      intro x hx
      by_cases h : P x
      · exact .inl ⟨x,mem_filter.mpr ⟨mem_univ _,h,hx⟩,Subset.refl _⟩
      · exact .inr h
    exact (enough X q hq).trans (by linarith [X.pr_compl P])
  have b : 3/4 ≤ Y.pr (fun x => ¬dnf D x) := by
    refine no.trans (Y.pr_mono ?_)
    rintro x hx ⟨A,hA,sub⟩
    exact hx (mono sub (mem_filter.mp hA).2.1)
  have pos : 1 ≤ m := by
    by_contra! h
    have h0 : ¬P ∅ := by
      intro e
      have r := Y.pr_none (f := fun x => ¬P x) (fun x hn => hn (mono (empty_subset _) e))
      linarith
    have r : X.pr (dnf D) = 0 := by
      apply X.pr_none
      rintro x ⟨A,hA,_⟩
      obtain ⟨pa,le⟩ := (mem_filter.mp hA).2
      have eq : A = ∅ := card_eq_zero.mp (by omega)
      exact h0 (eq ▸ pa)
    linarith
  have nz : 0 ≤ 2*(Fintype.card V:ℝ)*q := by
    by_contra! h
    have e : m = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  refine ⟨m,pos,Nat.floor_le nz,(exclude D a b).trans ?_⟩
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count D m (fun _ h => (mem_filter.mp h).2.2)) (by positivity)

/-- Theorem 4(3), an explicit log-square bound. It uses only the required
NO success probability, so in particular covers every product NO law. -/
theorem ceiling {X Y : Law (Finset V)} {S q p κ ε C : ℝ} {P : Finset V → Prop}
    (mono : Monotone P) (yes : X.pr P = 1) (no : 3/4 ≤ Y.pr (fun x => ¬P x))
    (hq : ∀ v, X.pr (fun x => v ∈ x) ≤ q) (exclude : Excludes X Y S)
    (s : 1 ≤ S) (bias : 0 < p) (prob : p ≤ 1) (ep : 0 < ε) (c : 1 ≤ C)
    (decay : κ*q ≤ 1) (balance : C*log (1/ε)/p ≤ κ) (budget : S*ε ≤ 1) :
    log S ^ 2 ≤ 4*Fintype.card V * log (Fintype.card V+1) := by
  obtain ⟨m,hm,med,st⟩ := separator mono yes no hq exclude
  have mm : (1:ℝ) ≤ m := by exact_mod_cast hm
  have sl := log_nonneg s
  have nl := log_nonneg (by simp : (1:ℝ) ≤ Fintype.card V+1)
  have a := log_le_log (by linarith) st
  rw [log_pow,Nat.cast_succ] at a
  have a' : log S ≤ 2*m*log (Fintype.card V+1) := a.trans (mul_le_mul_of_nonneg_right (by linarith) nl)
  have l := log_le_log (by linarith) ((le_div_iff₀ ep).mpr budget)
  rw [div_le_iff₀ bias] at balance
  have z : log S ≤ κ*p := l.trans ((le_mul_of_one_le_left (sl.trans l) c).trans balance)
  have pk : 0 ≤ κ := nonneg_of_mul_nonneg_left (sl.trans z) bias
  have k : log S ≤ κ := z.trans (mul_le_of_le_one_right pk prob)
  have b : m*log S ≤ 2*Fintype.card V := by
    calc
      _ ≤ (2*Fintype.card V*q)*κ := mul_le_mul med k sl (by linarith)
      _ = (2*Fintype.card V:ℝ)*(κ*q) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) decay
  nlinarith [mul_le_mul_of_nonneg_right a' sl,mul_le_mul_of_nonneg_right b nl]

end Sudan.Ceiling
