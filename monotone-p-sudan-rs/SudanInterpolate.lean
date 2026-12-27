module
public import SudanEliminate
public import SudanGrid
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section
open Finset Polynomial
namespace Sudan.Solve

abbrev Col := Σ _ : ℕ, ℕ

local instance colOrder : LinearOrder Col := LinearOrder.lift' (fun i => Nat.pair i.1 i.2) (by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp h
  rfl)

def height (Q d : ℕ) := (Q-1)/d

def cols (Q d : ℕ) : Finset Col :=
  (range (height Q d+1)).sigma fun b => range (Q-d*b)

theorem weighted {Q d : ℕ} {i : Col} (hi : i ∈ cols Q d) : i.2 + d*i.1 < Q := by
  have := mem_range.mp (mem_sigma.mp hi).2
  omega

theorem count (Q d : ℕ) :
    2 * (cols Q d).card + d * ((height Q d+1) * height Q d) = 2 * ((height Q d+1)*Q) := by
  let t := height Q d
  have h : d*t ≤ Q-1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have e : (cols Q d).card + d * ∑ b ∈ range (t+1), b = (t+1)*Q := by
    rw [cols,card_sigma,mul_sum,← sum_add_distrib]
    calc
      _ = ∑ _b ∈ range (t+1), Q := by
        apply sum_congr rfl
        intro b hb
        rw [card_range,Nat.sub_add_cancel]
        exact (Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hb))).trans (h.trans (Nat.sub_le _ _))
      _ = _ := by simp
  have hsum := sum_range_id_mul_two (t+1)
  rw [Nat.add_sub_cancel] at hsum
  change 2 * (cols Q d).card + d * ((t+1) * t) = 2 * ((t+1)*Q)
  rw [← hsum,← e]; ring

theorem count_bounds {Q d : ℕ} (hq : 1 ≤ Q) (hd : 1 ≤ d) :
    cutoff Q d < (cols Q d).card ∧ (cols Q d).card ≤ Q^2 := by
  let t := height Q d
  have u : d*t ≤ Q-1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have l : Q-1 < (t+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have v := count Q d
  have a : t+1 ≤ Q := by have : t ≤ Q-1 := Nat.div_le_self _ _; omega
  have e : d*t < Q := by omega
  have g := Nat.mul_lt_mul_of_pos_left e (Nat.succ_pos t)
  change 2*(cols Q d).card+d*((t+1)*t) = 2*((t+1)*Q) at v
  have b : (t+1)*Q < 2*(cols Q d).card := by nlinarith
  constructor
  · rw [cutoff,Nat.div_lt_iff_lt_mul (by omega : 0 < 3*d)]
    have lt := Nat.mul_lt_mul_of_pos_right b hd
    have ll := Nat.mul_le_mul_right Q (show Q ≤ (t+1)*d by omega)
    nlinarith
  · nlinarith [Nat.mul_le_mul_right Q a]

variable {K : Type} [Field K]

def row (x : Grid K) (i : Col) := x.1^i.2 * x.2^i.1

def build (S : Finset Col) (w : Col → K) : Polynomial K[X] :=
  ∑ i ∈ S, monomial i.1 (monomial i.2 (w i))

theorem read_entry {S : Finset Col} (w : Col → K) {i : Col} (hi : i ∈ S) :
    ((build S w).coeff i.1).coeff i.2 = w i := by
  simp only [build,finsetSum_coeff]
  rw [sum_eq_single_of_mem i hi]
  · rw [coeff_monomial_same,coeff_monomial_same]
  · intro j _ hne
    by_cases h : i.1 = j.1
    · have e : i.2 ≠ j.2 := by
        rintro t
        exact hne (Sigma.ext h.symm (heq_of_eq t.symm))
      rw [h,coeff_monomial_same,coeff_monomial_of_ne _ e]
    · rw [coeff_monomial_of_ne _ h,coeff_zero]

theorem build_height {Q d : ℕ} (w : Col → K) :
    (build (cols Q d) w).natDegree ≤ height Q d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hi).1))

theorem coeff_bound {Q d : ℕ} (w : Col → K) (j : ℕ) :
    ((build (cols Q d) w).coeff j).natDegree ≤ Q-1 := by
  rw [build,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [coeff_monomial_apply]
  split
  · exact (natDegree_monomial_le _).trans (by have := weighted hi; omega)
  · simp

theorem subst_bound {Q d : ℕ} (w : Col → K) {P : K[X]} (hp : P.natDegree ≤ d) :
    ((build (cols Q d) w).eval P).natDegree ≤ Q-1 := by
  rw [build,eval_finsetSum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [eval_monomial]
  refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_monomial_le _) (natDegree_pow_le_of_le _ hp)).trans ?_)
  rw [mul_comm i.1 d]; have := weighted hi; omega

theorem subst_row (S : Finset Col) (w : Col → K) (P : K[X]) (a : K) :
    ((build S w).eval P).eval a = Eliminate.dot S (row (a,P.eval a)) w := by
  simp only [build,eval_finsetSum,eval_monomial,eval_mul,eval_pow,Eliminate.dot,row]
  apply sum_congr rfl
  intro i _; ring

variable [Fintype K] [DecidableEq K] {Q d : ℕ}

/-- Serialize the rows in lexicographic grid order. -/
def rows (e : K ≃ Fin Q) (S : Finset (Grid K)) :=
  let enc := (e.prodCongr e).trans finProdFinEquiv
  ((S.image enc).sort (· ≤ ·)).map (fun i => row (enc.symm i))

def solution (e : K ≃ Fin Q) (d : ℕ) (S : Finset (Grid K)) :=
  Eliminate.solve (cols Q d) (rows e S)

def interpolate (e : K ≃ Fin Q) (d : ℕ) (S : Finset (Grid K)) :=
  build (cols Q d) (solution e d S)

theorem interpolated (e : K ≃ Fin Q) (hd : 1 ≤ d) {S : Finset (Grid K)}
    (sparse : S.card ≤ cutoff Q d) :
    interpolate e d S ≠ 0 ∧ (interpolate e d S).natDegree ≤ height Q d ∧
    (∀ i, ((interpolate e d S).coeff i).natDegree ≤ Q-1) ∧
    ∀ P : K[X], P.natDegree ≤ d → graph P ⊆ S →
      (interpolate e d S).eval P = 0 ∧ X - C P ∣ interpolate e d S := by
  have eq : Fintype.card K = Q := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hq : 1 ≤ Q := eq ▸ Fintype.card_pos
  let enc := (e.prodCongr e).trans finProdFinEquiv
  have hr : (rows e S).length < (cols Q d).card := by
    rw [rows,List.length_map,length_sort,card_image_of_injective _ enc.injective]
    exact sparse.trans_lt (count_bounds hq hd).1
  obtain ⟨⟨i,hi,hw⟩,van⟩ := Eliminate.correct _ _ hr
  refine ⟨?_,build_height _,coeff_bound _,?_⟩
  · intro hz
    have he := read_entry (solution e d S) hi
    change ((interpolate e d S).coeff i.1).coeff i.2 = _ at he
    rw [hz,coeff_zero,coeff_zero] at he
    exact hw he.symm
  · intro P hp sub
    have root : (interpolate e d S).eval P = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
      · intro a
        change ((build _ _).eval P).eval a = 0
        rw [subst_row]
        apply van
        refine List.mem_map.mpr ⟨enc (a,P.eval a), (mem_sort _).mpr
          (mem_image_of_mem _ (sub (mem_graph.mpr rfl))), ?_⟩
        exact congrArg row (enc.symm_apply_apply _)
      · rw [eq]; exact lt_of_le_of_lt (subst_bound _ hp) (by omega)
    exact ⟨root,dvd_iff_isRoot.mpr root⟩

end Sudan.Solve
