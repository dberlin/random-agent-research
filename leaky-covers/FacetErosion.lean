module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Uniform common erasure for conjunctions of affine threshold tests. -/
namespace LeakyCovers.FacetErosion
open Finset Real
open scoped Classical
noncomputable section

variable {α β : Type*} [Fintype α]

def prob (P : α → Prop) : ℝ := ((univ.filter P).card : ℝ) / Fintype.card α

def avg (f : α → ℝ) := (∑ x, f x) / Fintype.card α

def ind (P : Prop) : ℝ := if P then 1 else 0

theorem prob_eq (P : α → Prop) : prob P = avg (fun x => ind (P x)) := by
  simp [avg,ind,prob]

private theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

private theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem avg_add (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by rw [avg,sum_add_distrib,add_div]; rfl

private theorem avg_mul (a : ℝ) (f : α → ℝ) :
    avg (fun x => a*f x) = a*avg f := by rw [avg,← mul_sum,mul_div_assoc]; rfl

private theorem avg_sum (s : Finset β) (f : α → β → ℝ) :
    avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg (fun x => f x i) := by
  simp only [avg,div_eq_mul_inv,sum_mul]; rw [sum_comm]

private theorem avg_const [Nonempty α] (a : ℝ) : avg (fun _ : α => a) = a := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

private theorem prob_nn (P : α → Prop) : 0 ≤ prob P := by unfold prob; positivity

private theorem prob_le_one [Nonempty α] (P : α → Prop) : prob P ≤ 1 := by
  rw [prob,div_le_one (by positivity)]
  exact_mod_cast card_le_univ _

private theorem prob_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  rw [prob_eq,prob_eq]
  apply avg_mono; intro x
  by_cases p : P x
  · simp [ind,p,h x p]
  · simpa [ind,p] using ind_nn (Q x)

private theorem union_bound (s : Finset β) (P : β → α → Prop) {A : α → Prop}
    (h : ∀ x, A x → ∃ i ∈ s, P i x) :
    prob A ≤ ∑ i ∈ s, prob (P i) := by
  simp only [prob_eq]
  rw [← avg_sum s (fun x i => ind (P i x))]
  apply avg_mono; intro x
  by_cases t : A x
  · obtain ⟨i,hi,e⟩ := h x t
    apply le_trans _ (single_le_sum (f:=fun j => ind (P j x)) (fun _ _ => ind_nn _) hi)
    simp [ind,t,e]
  · rw [ind,ite_eq_right t]; exact sum_nonneg fun _ _ => ind_nn _

private theorem prob_or (P Q : α → Prop) :
    prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  simp only [prob_eq,← avg_add]
  apply avg_mono; intro x; by_cases p : P x <;> by_cases q : Q x <;> norm_num [ind,p,q]

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- Uniform menu occurrences, including multiplicities. `head` is a
single prescribed-set tail, not a simultaneous good event for all facets. -/
structure Menu (D : Ω → Finset I) (q H h : ℕ) (δ : ℝ) : Prop where
  size : ∀ ω, (D ω).card = q
  marginal : ∀ i, prob (fun ω => i ∈ D ω) ≤ (q:ℝ)/Fintype.card I
  head : ∀ A : Finset I, A.card = H → prob (fun ω => h < ((D ω) ∩ A).card) ≤ δ

def translate (R : Finset I) (x : (I → Bool)) : (I → Bool) :=
  fun i => if i ∈ R then !(x i) else x i

def flip (i : I) (x : (I → Bool)) := translate {i} x

private theorem avg_translate (R : Finset I) (f : (I → Bool) → ℝ) :
    avg (fun x => f (translate R x)) = avg f := by
  have inv : Function.Involutive (translate R) := by
    intro x; funext i; by_cases h : i ∈ R <;> simp [translate,h]
  exact congrArg (· / (Fintype.card ((I → Bool)):ℝ)) (Equiv.sum_comp (inv.toPerm _) f)

def site (f : (I → Bool) → β) (i : I) := prob fun x => f x ≠ f (flip i x)
def influence (f : (I → Bool) → β) := ∑ i, site f i

structure Facet (I : Type*) where
  coeff : I → ℝ
  threshold : ℝ

def score (a : Facet I) (x : (I → Bool)) := ∑ i, if x i then a.coeff i else 0

def accepts (a : Facet I) (x : (I → Bool)) := a.threshold ≤ score a x

def good (a : Facet I) (i : I) := decide (0 ≤ a.coeff i)

def sign (b x : Bool) : ℝ := if x = b then -1 else 1

def walk (a : Facet I) (A : Finset I) (x : (I → Bool)) :=
  ∑ i ∈ A, sign (good a i) (x i)

private theorem score_flip (a : Facet I) (i : I) (x : (I → Bool)) :
    score a (flip i x) = score a x + sign (good a i) (x i)*|a.coeff i| := by
  classical
  unfold score
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => if x j then a.coeff j else 0)
    (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, if flip i x j then a.coeff j else 0) =
      ∑ j ∈ univ.erase i, if x j then a.coeff j else 0 := by
    apply sum_congr rfl; intro j hj; simp [flip,translate,(mem_erase.mp hj).1]
  rw [e]
  by_cases h : 0 ≤ a.coeff i
  · cases hx : x i <;> simp [flip,translate,good,sign,h,hx,abs_of_nonneg h] <;> ring
  · cases hx : x i <;> simp [flip,translate,good,sign,h,hx,abs_of_neg (not_le.mp h)] <;> ring

private theorem mgf (a : Facet I) (A : Finset I) (t : ℝ) :
    avg (fun x => exp (t*walk a A x)) ≤ exp (A.card*t^2/2) := by
  let f (i : I) (b : Bool) := if i ∈ A then exp (t*sign (good a i) b) else 1
  have fact (x : (I → Bool)) : exp (t*walk a A x) = ∏ i, f i (x i) := by
    rw [walk,mul_sum,Real.exp_sum]; unfold f; rw [← prod_filter]; simp
  have bb (i : I) : (∑ b, f i b)/2 = if i ∈ A then cosh t else 1 := by
    by_cases hi : i ∈ A
    · cases e : good a i <;> simp [f,hi,sign,e,Real.cosh_eq,add_comm]
    · simp [f,hi]
  calc
    _ = ∏ i, (∑ b, f i b)/2 := by
      simp only [avg,fact,← Fintype.prod_sum f,prod_div_distrib,prod_const,card_univ,
        Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    _ = (cosh t)^A.card := by simp_rw [bb]; rw [← prod_filter]; simp
    _ ≤ (exp (t^2/2))^A.card :=
      pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-! Surface estimate. Accumulate the signed sums on the disjoint sets
where the first facet fails. A single exponential moment of the resulting
function replaces a separate entropy argument for those sets. -/

private def lost (U V : (I → Bool) → Prop) (x : (I → Bool)) := ind (U x ∧ ¬ V x)

private theorem oriented (P Q U V : Prop) (h : V → U) :
    ind ((P ∧ U) ≠ (Q ∧ V)) ≤ ind (P ≠ Q) +
      (-1 * ind (P ∧ ¬ U) + 1 * ind (Q ∧ ¬ V)) := by
  by_cases p : P <;> by_cases q : Q <;> by_cases u : U <;> by_cases v : V <;>
    first | exact (u (h v)).elim | norm_num [ind,p,q,u,v]

private theorem edge (U : (I → Bool) → Prop) (a : Facet I) (i : I) (x : (I → Bool)) :
    let y := flip i x
    let J := lost U (accepts a)
    ind ((U x ∧ accepts a x) ≠ (U y ∧ accepts a y)) ≤ ind (U x ≠ U y) +
      (sign (good a i) (x i)*J x + sign (good a i) (y i)*J y) := by
  intro y J
  have e : sign (good a i) (y i) = -sign (good a i) (x i) := by
    unfold y flip translate; simp only [mem_singleton,ite_true]
    cases good a i <;> cases x i <;> norm_num [sign]
  have eq := score_flip a i x
  change score a y = _ at eq
  rw [e]
  by_cases b : x i = good a i
  · rw [show sign (good a i) (x i) = -1 by simp [sign,b]] at eq ⊢
    rw [neg_neg]
    exact oriented _ _ _ _ (by unfold accepts; intro; linarith [abs_nonneg (a.coeff i)])
  · rw [show sign (good a i) (x i) = 1 by simp [sign,b]] at eq ⊢
    rw [ne_comm,ne_comm (a:=U x),add_comm (1*J x)]
    exact oriented _ _ _ _ (by unfold accepts; intro; linarith [abs_nonneg (a.coeff i)])

private theorem increment (U : (I → Bool) → Prop) (a : Facet I) :
    influence (fun x => U x ∧ accepts a x) ≤ influence U +
      2*avg (fun x => lost U (accepts a) x * walk a univ x) := by
  let J := lost U (accepts a)
  have l (i : I) : site (fun x => U x ∧ accepts a x) i ≤ site U i +
      2*avg (fun x => J x*sign (good a i) (x i)) := by
    let f := fun x : (I → Bool) => J x*sign (good a i) (x i)
    rw [site,site,prob_eq,prob_eq,two_mul]
    have r : avg (fun x => f (flip i x)) = avg f := avg_translate {i} f
    apply le_trans (avg_mono (fun x => edge U a i x))
    simp only [avg_add,mul_comm (sign _ _)]
    change _ + (avg f + avg (fun x => f (flip i x))) ≤ _
    rw [r]
  unfold influence
  simp only [walk,mul_sum,avg_sum]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => l i

variable {F : Type*}

def hit (a : F → Facet I) (s : Finset F) (x : (I → Bool)) := ∀ j ∈ s, accepts (a j) x

private theorem witness (a : F → Facet I) (s : Finset F) (t : ℝ) :
    ∃ W : (I → Bool) → ℝ, (∀ x, hit a s x → W x = 0) ∧ influence (hit a s) ≤ 2*avg W ∧
      avg (fun x => exp (t*W x)) ≤ 1 + s.card*exp (Fintype.card I*t^2/2) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,fun _ _ => rfl,?_,?_⟩
    · simp [influence,site,hit,prob,avg_const]
    · simp [avg_const]
  | insert j s hj ih =>
    obtain ⟨W,zero,bound,moment⟩ := ih
    let U := hit a s
    let J := lost U (accepts (a j))
    let Z := walk (a j) univ
    have eq : hit a (insert j s) = fun x => U x ∧ accepts (a j) x := by
      funext x; simp [hit,U,and_comm]
    rw [eq]
    refine ⟨fun x => W x + J x*Z x,fun x h => ?_,?_,?_⟩
    · simp [zero x h.1,J,lost,ind,h.2]
    · rw [avg_add,mul_add]
      exact (increment U (a j)).trans (add_le_add bound le_rfl)
    have h (x : (I → Bool)) : exp (t*(W x + J x*Z x)) ≤ exp (t*W x) + exp (t*Z x) := by
      by_cases q : U x ∧ ¬ accepts (a j) x
      · simp only [zero x q.1,J,lost,ind,ite_eq_left q,one_mul,zero_add]
        exact le_add_of_nonneg_left (exp_pos _).le
      · simp only [J,lost,ind,ite_eq_right q,zero_mul,add_zero]
        exact le_add_of_nonneg_right (exp_pos _).le
    apply (avg_mono h).trans
    rw [avg_add,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    have z : avg (fun x => exp (t*Z x)) ≤ exp (Fintype.card I*t^2/2) := by
      simpa only [card_univ] using mgf (a j) univ t
    linarith

private theorem exp_avg [Nonempty α] (t : ℝ) (W : α → ℝ) :
    exp (t*avg W) ≤ avg (fun x => exp (t*W x)) := by
  have l (x) : exp (t*avg W) * ((t*W x + (1 - t*avg W))) ≤ exp (t*W x) := by
    have q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*W x - t*avg W))
      (Real.exp_pos (t*avg W)).le
    rw [← exp_add,add_sub_cancel] at q
    linarith
  have b := avg_mono l
  rw [avg_mul,avg_add,avg_mul,avg_const] at b
  simpa using b

def surfaceBound (N K : ℕ) := 2*sqrt (2*N*log (2*K))

theorem surface (a : F → Facet I) (s : Finset F) {K : ℕ} (hk : 1 ≤ K)
    (size : s.card ≤ K) (hn : 0 < Fintype.card I) :
    influence (hit a s) ≤ surfaceBound (Fintype.card I) K := by
  let n := (Fintype.card I:ℝ)
  let r := sqrt (2*n*log (2*K))
  have np : 0 < n := by unfold n; positivity
  have kp : (1:ℝ) ≤ K := by exact_mod_cast hk
  have lp : 0 < log (2*K) := log_pos (by linarith)
  have rp : 0 < r := by unfold r; positivity
  let t := r/n
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨W,_,q,g⟩ := witness a s t
  have v : exp (t*avg W) ≤ exp (log (2*K) + n*t^2/2) := by
    rw [exp_add,exp_log (by positivity)]
    apply (exp_avg t W).trans (g.trans _)
    have l : 1 ≤ exp (n*t^2/2) := Real.one_le_exp (by positivity)
    have c : (s.card:ℝ) ≤ K := by exact_mod_cast size
    change 1 + _*exp (n*t^2/2) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right c (exp_pos (n*t^2/2)).le]
  have e : log (2*K) + n*t^2/2 = t*r := by
    have eq : r^2 = 2*n*log (2*K) := Real.sq_sqrt (by positivity)
    unfold t; field_simp; linarith
  have b := (mul_le_mul_iff_of_pos_left tp).mp ((Real.exp_le_exp.mp v).trans_eq e)
  exact q.trans (mul_le_mul_of_nonneg_left b (by norm_num))

/-! Mark the largest coefficients of each individual facet. Ties can be
resolved arbitrarily. The construction also allows all sites to be marked. -/

structure Marking (a : Facet I) (H : ℕ) where
  marked : Finset I
  count : marked.card = H
  v : ℝ
  nonneg : 0 ≤ v
  large : ∀ i ∈ marked, v ≤ |a.coeff i|
  small : ∀ i ∉ marked, |a.coeff i| ≤ v

private theorem top_sites (f : I → ℝ) (H : ℕ) (le : H ≤ Fintype.card I) :
    ∃ A : Finset I, A.card = H ∧ ∀ i ∈ A, ∀ j ∉ A, f j ≤ f i := by
  induction H with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ H ih =>
    obtain ⟨A,c,e⟩ := ih (by omega)
    have hn : (univ \ A).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ,c]; omega
    obtain ⟨k,hk,q⟩ := exists_max_image _ f hn
    refine ⟨insert k A,by rw [card_insert_of_notMem (mem_sdiff.mp hk).2,c],?_⟩
    intro i hi j hj
    have t := (not_or.mp (mt mem_insert.mpr hj)).2
    rcases mem_insert.mp hi with rfl | l
    · exact q j (mem_sdiff.mpr ⟨mem_univ _,t⟩)
    · exact e i l j t

theorem marking (a : Facet I) {H : ℕ} (le : H ≤ Fintype.card I) :
    Nonempty (Marking a H) := by
  obtain ⟨A,c,e⟩ := top_sites (fun i => |a.coeff i|) H le
  rcases (univ \ A).eq_empty_or_nonempty with z | nz
  · refine ⟨⟨A,c,0,le_rfl,fun _ _ => abs_nonneg _,fun j hj => ?_⟩⟩
    have h : j ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hj⟩
    simp [z] at h
  obtain ⟨j,hj,r⟩ := exists_max_image _ (fun i => |a.coeff i|) nz
  exact ⟨⟨A,c,_,abs_nonneg (a.coeff j),fun i hi => e i hi _ (mem_sdiff.mp hj).2,
    fun i hi => r i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)⟩⟩

variable {H K q h : ℕ} {δ : ℝ}

def few (a : Facet I) (m : Marking a H) (x : (I → Bool)) :=
  (m.marked.filter fun i => x i = good a i).card < (H:ℝ)/4

/-- A one-sided binomial tail directly on the full cube. -/
theorem few_bound (a : Facet I) (m : Marking a H) :
    prob (few a m) ≤ exp (-(H:ℝ)/8) := by
  have l (x : (I → Bool)) : ind (few a m x) ≤ exp (-(H:ℝ)/4)*exp (1/2*walk a m.marked x) := by
    unfold ind; split
    · rename_i hx
      have eq : walk a m.marked x = (H:ℝ) -
          2*(m.marked.filter fun i => x i = good a i).card := by
        have b (i : I) : sign (good a i) (x i) = 1-2*(if x i = good a i then 1 else 0) := by
          unfold sign; split <;> norm_num
        simp only [walk,b,sum_sub_distrib,sum_const,nsmul_eq_mul,m.count,mul_one,← mul_sum,sum_boole]
      rw [← exp_add,eq]; apply Real.one_le_exp; unfold few at hx; linarith
    · positivity
  rw [prob_eq]; apply (avg_mono l).trans
  rw [avg_mul]
  apply (mul_le_mul_of_nonneg_left (mgf a m.marked (1/2)) (exp_pos _).le).trans_eq
  rw [m.count,← exp_add]; congr 1; ring

def tighten (a : Facet I) (m : Marking a H) (j : ℕ) : Facet I :=
  ⟨a.coeff,a.threshold+j*m.v⟩

def level (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H) (j : ℕ) :=
  hit (fun r => tighten (a r) (m r) j) s

omit [DecidableEq I] in
private theorem level_iff (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (j : ℕ) (x : (I → Bool)) :
    level a s m j x ↔ ∀ r ∈ s, (a r).threshold+j*(m r).v ≤ score (a r) x := Iff.rfl

omit [DecidableEq I] in
private theorem level_zero (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H) :
    level a s m 0 = hit a s := by
  funext x; simp [level_iff,hit,accepts]

private def exception (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (x : (I → Bool)) := ∃ r ∈ s, few (a r) (m r) x

private theorem exception_bound (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (size : s.card ≤ K) : prob (exception a s m) ≤ K*exp (-(H:ℝ)/8) := by
  apply (union_bound s (fun r => few (a r) (m r)) (fun _ t => t)).trans
  apply (sum_le_sum (fun r _ => few_bound (a r) (m r))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (exp_pos _).le

private theorem many_edges (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (j : ℕ) (x : (I → Bool)) (hx : level a s m j x) (fail : ¬ level a s m (j+1) x)
    (regular : ¬ exception a s m x) :
    (H:ℝ)/4 ≤ ∑ i, ind (level a s m j x ≠ level a s m j (flip i x)) := by
  rw [level_iff] at fail
  push Not at fail
  obtain ⟨r,hr,e⟩ := fail
  let A := (m r).marked.filter fun i => x i = good (a r) i
  have l : (H:ℝ)/4 ≤ A.card := le_of_not_gt (fun h => regular ⟨r,hr,h⟩)
  have cross (i) (hi : i ∈ A) : ¬ level a s m j (flip i x) := by
    obtain ⟨u,v⟩ := mem_filter.mp hi
    intro h
    have b := (level_iff ..).mp h r hr
    rw [score_flip,sign,ite_eq_left v] at b
    push_cast at e
    linarith [(m r).large i u]
  apply l.trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => ind_nn _))
  rw [← show (∑ _i ∈ A, (1:ℝ)) = A.card by simp]
  exact sum_le_sum fun i hi => by simp [ind,hx,cross i hi]

def stepPrice (N K H : ℕ) := 4*surfaceBound N K/H + K*exp (-(H:ℝ)/8)

private theorem one_step (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (hk : 1 ≤ K) (size : s.card ≤ K) (hn : 0 < Fintype.card I) (hp : 0 < H) (j : ℕ) :
    prob (fun x => level a s m j x ∧ ¬ level a s m (j+1) x) ≤ stepPrice (Fintype.card I) K H := by
  let U := level a s m j
  let E := exception a s m
  have charge (x : (I → Bool)) :
      ind (level a s m j x ∧ ¬ level a s m (j+1) x) ≤
        4/(H:ℝ)*(∑ i, ind (U x ≠ U (flip i x))) + ind (E x) := by
    have nn : 0 ≤ 4/(H:ℝ)*(∑ i, ind (U x ≠ U (flip i x))) :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => ind_nn _)
    by_cases e : E x
    · rw [show ind (E x) = 1 by simp [ind,e]]
      exact le_add_of_nonneg_of_le nn (by unfold ind; split <;> norm_num)
    by_cases h : level a s m j x ∧ ¬ level a s m (j+1) x
    · rw [show ind (level a s m j x ∧ ¬ level a s m (j+1) x) = 1 by simp [ind,h]]
      apply le_add_of_le_of_nonneg _ (ind_nn _)
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have l : (H:ℝ)/4 ≤ ∑ i, ind (U x ≠ U (flip i x)) :=
        many_edges a s m j x h.1 h.2 e
      change _ ≤ 4*(∑ i, ind (U x ≠ U (flip i x)))
      linarith
    · rw [show ind (level a s m j x ∧ ¬ level a s m (j+1) x) = 0 by simp [ind,h]]
      exact add_nonneg nn (ind_nn _)
  rw [prob_eq]
  apply (avg_mono charge).trans
  rw [avg_add,avg_mul,avg_sum,← prob_eq]
  apply add_le_add _ (exception_bound a s m size)
  have b : influence U ≤ surfaceBound (Fintype.card I) K := surface _ _ hk size hn
  simp only [influence,site,prob_eq] at b
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4/(H:ℝ))).trans_eq (by ring)

theorem tail_erosion (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (hk : 1 ≤ K) (size : s.card ≤ K) (hn : 0 < Fintype.card I) (hp : 0 < H) (q : ℕ) :
    prob (fun x => hit a s x ∧ ¬ level a s m q x) ≤ q*stepPrice (Fintype.card I) K H := by
  induction q with
  | zero => simp [level_zero,prob]
  | succ q ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (add_le_add ih (one_step a s m hk size hn hp q))
    apply le_trans _ (prob_or ..)
    apply prob_mono; intro x hx
    exact if e : level a s m q x then Or.inr ⟨e,hx.2⟩ else Or.inl ⟨hx.1,e⟩

/-! Translate along fixed paths only. No distributional assertion about
the input after conditioning on the identity of a failing facet is needed. -/

def robust (U : (I → Bool) → Prop) (D : Finset I) (x : (I → Bool)) :=
  ∀ y : (I → Bool), (∀ i ∉ D, x i = y i) → U y

def erosion (U : (I → Bool) → Prop) (D : Finset I) :=
  prob (fun x => U x ∧ ¬ robust U D x)

private theorem shift_prob (R : Finset I) (U : (I → Bool) → Prop) :
    prob (fun x => U (translate R x)) = prob U := by
  rw [prob_eq,prob_eq]; exact avg_translate R (fun x => ind (U x))

private theorem path_bound (U : (I → Bool) → Prop) (R : Finset I) :
    prob (fun x => U x ≠ U (translate R x)) ≤ ∑ i ∈ R, site U i := by
  induction R using Finset.induction_on with
  | empty =>
    have e (x : (I → Bool)) : translate ∅ x = x := by funext i; simp [translate]
    simp [e,prob]
  | insert i R hi ih =>
    have eq (x : (I → Bool)) : translate (insert i R) x = flip i (translate R x) := by
      funext j; by_cases e : j = i
      · subst j; simp [translate,flip,hi]
      · simp [flip,translate,e]
    rw [sum_insert hi,site,← shift_prob R (fun x => U x ≠ U (flip i x))]
    apply le_trans _ (add_le_add le_rfl ih)
    apply le_trans _ (prob_or ..)
    apply prob_mono; intro x hx
    rw [eq] at hx
    by_cases h : U x = U (translate R x)
    · exact Or.inl (by rw [← h]; exact hx)
    · exact Or.inr h

omit [DecidableEq I] in
private theorem score_loss (a : Facet I) (m : Marking a H) (D : Finset I)
    (x y : (I → Bool)) (diff : ∀ i, x i ≠ y i → i ∈ D ∧ i ∉ m.marked) :
    score a x - score a y ≤ D.card*m.v := by
  let f := fun i => (if x i then a.coeff i else 0) - (if y i then a.coeff i else 0)
  have eq : ∑ i ∈ D, f i = ∑ i, f i := by
    apply sum_subset (subset_univ _); intro i _ hi
    have e : x i = y i := by by_contra ne; exact hi (diff i ne).1
    simp [f,e]
  rw [score,score,← sum_sub_distrib,← eq]
  apply le_trans _ (show (∑ _i ∈ D, m.v) ≤ D.card*m.v by rw [sum_const,nsmul_eq_mul])
  apply sum_le_sum; intro i _
  by_cases h : x i = y i
  · simpa [f,h] using m.nonneg
  have b := abs_le.mp (m.small i (diff i h).2)
  unfold f; split_ifs <;> linarith [m.nonneg]

def bad (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (h : ℕ) (D : Finset I) := ∃ r ∈ s, h < (D ∩ (m r).marked).card

def short (D : Finset I) (h : ℕ) := (range (h+1)).biUnion fun j => powersetCard j D

def pathCount (q h : ℕ) := ∑ j ∈ range (h+1), q.choose j

omit [Fintype I] in
private theorem short_count (D : Finset I) (h : ℕ) : (short D h).card ≤ pathCount D.card h := by
  unfold short; apply card_biUnion_le.trans; simp [pathCount]

omit [Fintype I] in
private theorem short_subset {D R : Finset I} (hr : R ∈ short D h) : R ⊆ D := by
  obtain ⟨_,_,r⟩ := mem_biUnion.mp hr; exact (mem_powersetCard.mp r).1

private theorem witness_path (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (D : Finset I) (ok : ¬ bad a s m h D) (x : (I → Bool))
    (lost : hit a s x ∧ ¬ robust (hit a s) D x) :
    ∃ R ∈ short D h, hit a s x ≠ hit a s (translate R x) ∨
      (hit a s (translate R x) ∧ ¬ level a s m D.card (translate R x)) := by
  have l := lost.2
  unfold robust hit at l; push Not at l
  obtain ⟨y,agree,r,hr,fail⟩ := l
  let R := (D ∩ (m r).marked).filter fun i => x i ≠ y i
  have size : R.card ≤ h := (card_le_card (filter_subset ..)).trans
    (le_of_not_gt (fun t => ok ⟨r,hr,t⟩))
  have sub : R ⊆ D := (filter_subset ..).trans inter_subset_left
  have diff (i : I) (hi : translate R x i ≠ y i) : i ∈ D ∧ i ∉ (m r).marked := by
    have ne : x i ≠ y i := fun eq => hi (by simp [translate,R,eq])
    have inside : i ∈ D := by by_contra u; exact ne (agree i u)
    refine ⟨inside,fun u => hi ?_⟩
    have mem : i ∈ R := mem_filter.mpr ⟨mem_inter.mpr ⟨inside,u⟩,ne⟩
    rw [translate,ite_eq_left mem]
    cases e : x i <;> cases t : y i <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_true,
      Bool.not_false,not_false_eq_true,Bool.false_eq_true]
  refine ⟨R,mem_biUnion.mpr ⟨R.card,mem_range.mpr (Nat.lt_succ_of_le size),
    mem_powersetCard.mpr ⟨sub,rfl⟩⟩,?_⟩
  by_cases h : hit a s (translate R x)
  · refine Or.inr ⟨h,fun t => ?_⟩
    have p := (level_iff ..).mp t r hr
    unfold accepts at fail
    linarith [score_loss (a r) (m r) D _ _ diff]
  exact Or.inl (fun eq => h (eq.mp lost.1))

private theorem good_cut (a : F → Facet I) (s : Finset F) (m : ∀ r, Marking (a r) H)
    (hk : 1 ≤ K) (size : s.card ≤ K) (hn : 0 < Fintype.card I) (hp : 0 < H)
    (D : Finset I) (ok : ¬ bad a s m h D) :
    erosion (hit a s) D ≤ pathCount D.card h *
      ((∑ i ∈ D, site (hit a s) i) + D.card*stepPrice (Fintype.card I) K H) := by
  let U := hit a s
  let Q := fun x => U x ∧ ¬ level a s m D.card x
  let P := fun (R : Finset I) (x : (I → Bool)) => U x ≠ U (translate R x) ∨ Q (translate R x)
  let t := (∑ i ∈ D, site U i) + D.card*stepPrice (Fintype.card I) K H
  have l (R : Finset I) (hr : R ∈ short D h) : prob (P R) ≤ t := by
    apply (prob_or (fun x => U x ≠ U (translate R x)) (fun x => Q (translate R x))).trans
    rw [shift_prob]
    exact add_le_add ((path_bound U R).trans (sum_le_sum_of_subset_of_nonneg
      (short_subset hr) (fun _ _ _ => prob_nn _))) (tail_erosion a s m hk size hn hp _)
  apply (union_bound (short D h) P (witness_path a s m D ok)).trans
  apply (sum_le_sum l).trans
  rw [sum_const,nsmul_eq_mul]
  have nn : 0 ≤ ∑ i ∈ D, site U i := sum_nonneg fun _ _ => prob_nn _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (short_count D h))
    (by unfold t stepPrice surfaceBound; positivity)

variable {D : Ω → Finset I}

private theorem bad_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ) (a : F → Facet I)
    (s : Finset F) (m : ∀ r, Marking (a r) H) (size : s.card ≤ K) :
    prob (fun ω => bad a s m h (D ω)) ≤ K*δ := by
  apply (union_bound s (fun r ω => h < (D ω ∩ (m r).marked).card) (fun _ t => t)).trans
  apply (sum_le_sum (fun r _ => menu.head _ (m r).count)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) hd

private theorem marginal_bound (menu : Menu D q H h δ) (U : (I → Bool) → Prop) :
    avg (fun ω => ∑ i ∈ D ω, site U i) ≤ (q:ℝ)/Fintype.card I * influence U := by
  have e (ω : Ω) : ∑ i ∈ D ω, site U i = ∑ i, site U i * ind (i ∈ D ω) := by
    rw [← show univ.filter (fun i => i ∈ D ω) = D ω by simp, sum_filter]
    apply sum_congr rfl; intro i _
    by_cases l : i ∈ D ω <;> simp [ind,l]
  simp only [e,avg_sum,avg_mul,influence,mul_sum]
  apply sum_le_sum; intro i _
  rw [← prob_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right (menu.marginal i) (prob_nn _)

def menuPrice (N K q H h : ℕ) (δ : ℝ) :=
  K * δ + pathCount q h * ((q:ℝ)/N*surfaceBound N K + q*stepPrice N K H)

/-- Whole-conjunction loss, for every intersection tested against the same
uniform multiset. The menu's marginal is used only after removing the
good-cut restriction from nonnegative charges. -/
theorem menu_erosion [Nonempty Ω] (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (a : F → Facet I) (s : Finset F) (size : s.card ≤ K) :
    avg (fun ω => erosion (hit a s) (D ω)) ≤ menuPrice (Fintype.card I) K q H h δ := by
  let m := fun r => Classical.choice (marking (a r) hm)
  let U := hit a s
  let E := fun ω => bad a s m h (D ω)
  let t := (q:ℝ)*stepPrice (Fintype.card I) K H
  have hn := hp.trans_le hm
  have step (ω) :
      erosion U (D ω) ≤ ind (E ω) + pathCount q h * ((∑ i ∈ D ω, site U i) + t) := by
    by_cases u : E ω
    · rw [show ind (E ω) = 1 by simp [ind,u]]
      apply (prob_le_one _).trans (le_add_of_nonneg_right _)
      have nn : 0 ≤ ∑ i ∈ D ω, site U i := sum_nonneg fun _ _ => prob_nn _
      unfold t stepPrice surfaceBound; positivity
    rw [show ind (E ω) = 0 by simp [ind,u],zero_add]
    simpa only [menu.size] using good_cut a s m hk size hn hp (D ω) u
  apply (avg_mono step).trans
  rw [avg_add,← prob_eq,avg_mul,avg_add,avg_const]
  apply add_le_add (bad_bound menu hd a s m size)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add ((marginal_bound menu U).trans (mul_le_mul_of_nonneg_left
    (surface a s hk size hn) (by positivity))) le_rfl

/-! Exact facet semantics for eroding an already restricted conjunction.
Each facet has its own minimizing completion. -/

def restrict (a : Facet I) (D : Finset I) : Facet I :=
  ⟨fun i => if i ∈ D then 0 else a.coeff i,
    a.threshold - ∑ i ∈ D, min 0 (a.coeff i)⟩

omit [DecidableEq I] in
private theorem bit_min (a : ℝ) (b : Bool) : min 0 a ≤ if b then a else 0 := by
  split; exact min_le_right ..; exact min_le_left ..

private theorem worst (a : Facet I) (D : Finset I) (x : (I → Bool)) :
    robust (accepts a) D x ↔ accepts (restrict a D) x := by
  let y : (I → Bool) := fun i => if i ∈ D then !(good a i) else x i
  have agree (i) (hi : i ∉ D) : x i = y i := by simp [y,hi]
  have eq : score a y = score (restrict a D) x + ∑ i ∈ D, min 0 (a.coeff i) := by
    have e : (∑ i ∈ D, min 0 (a.coeff i)) =
        ∑ i, if i ∈ D then min 0 (a.coeff i) else 0 := by rw [← sum_filter]; simp
    rw [e,score,score,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases hi : i ∈ D
    · by_cases h : 0 ≤ a.coeff i
      · simp [y,hi,restrict,good,h]
      · simp [y,hi,restrict,good,h,min_eq_right (not_le.mp h).le]
    · simp [y,restrict,hi]
  have iff : accepts (restrict a D) x ↔ accepts a y := by
    rw [accepts,accepts,eq]
    exact sub_le_iff_le_add
  rw [iff]
  refine ⟨fun h => h y agree,fun h z hz => h.trans ?_⟩
  apply sum_le_sum; intro i _
  by_cases hi : i ∈ D
  · have e : (if y i then a.coeff i else 0) = min 0 (a.coeff i) := by
      by_cases l : 0 ≤ a.coeff i
      · simp [y,hi,good,l]
      · simp [y,hi,good,l,min_eq_right (not_le.mp l).le]
    rw [e]; exact bit_min _ _
  · rw [← agree i hi,hz i hi]

theorem robust_iff (a : F → Facet I) (s : Finset F) (D : Finset I) (x : (I → Bool)) :
    robust (hit a s) D x ↔ hit (fun r => restrict (a r) D) s x := by
  constructor
  · intro u r hr; exact (worst ..).mp fun y hy => u y hy r hr
  · intro u y hy r hr; exact (worst ..).mpr (u r hr) y hy

omit [Fintype I] in
theorem robust_union (U : (I → Bool) → Prop) (E D : Finset I) :
    robust U (E ∪ D) = robust (robust U E) D := by
  funext x; apply propext
  constructor
  · intro u y hy z hz; apply u; intro i hi
    rw [mem_union,not_or] at hi
    exact (hy i hi.2).trans (hz i hi.1)
  intro u y hy
  let z : (I → Bool) := fun i => if i ∈ D then y i else x i
  apply u z (fun i hi => by simp [z,hi])
  intro i hi
  by_cases h : i ∈ D
  · simp [z,h]
  · exact (ite_eq_right h).trans (hy i (by simp [h,hi]))

/-- Conditional on any fixed erasure history, the next loss is measured
on the original fair cube, not under the law conditioned on survival. -/
theorem increment_erosion [Nonempty Ω] (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (a : F → Facet I) (s : Finset F) (size : s.card ≤ K) (E : Finset I) :
    avg (fun ω => prob (fun x => robust (hit a s) E x ∧ ¬ robust (hit a s) (E ∪ D ω) x))
      ≤ menuPrice (Fintype.card I) K q H h δ := by
  have eq : robust (hit a s) E = hit (fun r => restrict (a r) E) s :=
    funext fun x => propext (robust_iff ..)
  simp only [robust_union,eq]
  exact menu_erosion menu hd hp hm hk _ s size

/-! Necessary influence inequality for a pointwise leaky vote cover.
The alphabet is arbitrary; only the one correct label at the starting
endpoint of each directed edge is charged. -/

variable {G T : Type*} [Fintype T]

def mass (U : T → (I → Bool) → Prop) (c : T → G) (w : T → ℝ) (x : (I → Bool)) (d : G) :=
  ∑ t, w t * ind (U t x ∧ c t = d)

structure Votes (U : T → (I → Bool) → Prop) (c : T → G) (w : T → ℝ) (f : (I → Bool) → G) : Prop where
  nonneg : ∀ t, 0 ≤ w t
  correct : ∀ x, 1 ≤ mass U c w x (f x)
  wrong : ∀ x d, d ≠ f x → mass U c w x d ≤ 1/2

variable {c : T → G} {w : T → ℝ} {f : (I → Bool) → G} {U : T → (I → Bool) → Prop}

omit [Fintype I] [DecidableEq I] in
private theorem vote_drop (votes : Votes U c w f) (x y : (I → Bool)) (ne : f x ≠ f y)
    (P : T → Prop) (charge : ∀ t, U t x → ¬ U t y → P t) :
    1 ≤ 2 * ∑ t, w t * ind (P t) := by
  have drop : mass U c w x (f x) - mass U c w y (f x) ≤ ∑ t, w t * ind (P t) := by
    rw [mass,mass,← sum_sub_distrib]
    apply sum_le_sum; intro t _
    rw [← mul_sub]; apply mul_le_mul_of_nonneg_left _ (votes.nonneg t)
    by_cases u : U t x ∧ c t = f x
    · by_cases r : U t y
      · simpa [ind,u.1,u.2,r] using ind_nn (P t)
      · simp [ind,u.1,u.2,r,charge t u.1 r]
    rw [show ind (U t x ∧ c t = f x) = 0 by simp [ind,u]]
    exact (sub_nonpos.mpr (ind_nn _)).trans (ind_nn _)
  linarith [votes.correct x,votes.wrong y _ ne]

omit [Fintype I] [DecidableEq I] in
private theorem edge_loss (votes : Votes U c w f) (x y : (I → Bool)) :
    ind (f x ≠ f y) ≤ 2 * ∑ t, w t * ind (U t x ≠ U t y) := by
  by_cases e : f x ≠ f y
  · rw [show ind (f x ≠ f y) = 1 by simp [ind,e]]
    exact vote_drop votes x y e _ fun _ hx hy eq => hy (eq.mp hx)
  rw [show ind (f x ≠ f y) = 0 by simp [ind,e]]
  exact mul_nonneg (by norm_num) (sum_nonneg fun t _ => mul_nonneg (votes.nonneg t) (ind_nn _))

theorem influence_votes (votes : Votes U c w f) :
    influence f ≤ 2 * ∑ t, w t * influence (U t) := by
  have each (i : I) : site f i ≤ 2 * ∑ t, w t * site (U t) i := by
    simp only [site,prob_eq]
    have b := avg_mono (fun x => edge_loss votes x (flip i x))
    simp only [avg_mul,avg_sum] at b
    exact b
  apply (sum_le_sum (s:=univ) fun i _ => each i).trans
  rw [← mul_sum,sum_comm]; simp only [influence,← mul_sum,le_refl]

theorem necessary_influence (a : T → F → Facet I) (s : T → Finset F)
    (votes : Votes (fun t => hit (a t) (s t)) c w f) (hk : 1 ≤ K)
    (size : ∀ t, (s t).card ≤ K) (hn : 0 < Fintype.card I) :
    influence f ≤ 2 * (∑ t, w t) * surfaceBound (Fintype.card I) K := by
  apply (influence_votes votes).trans
  rw [mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (surface _ _ hk (size t) hn) (votes.nonneg t)

theorem parity_price (a : T → F → Facet I) (s : T → Finset F)
    (votes : Votes (fun t => hit (a t) (s t)) c w f) (hk : 1 ≤ K)
    (size : ∀ t, (s t).card ≤ K) (hn : 0 < Fintype.card I)
    (changes : ∀ i x, f x ≠ f (flip i x)) :
    (Fintype.card I:ℝ)/(2 * surfaceBound (Fintype.card I) K) ≤ ∑ t, w t := by
  have b := necessary_influence a s votes hk size hn
  have eq : influence f = Fintype.card I := by
    simp only [influence,site,prob_eq,ind,ite_eq_left (changes _ _),avg_const,sum_const,
      card_univ,nsmul_eq_mul,mul_one]
  have kp : (1:ℝ) ≤ K := by exact_mod_cast hk
  have l : 0 < log (2*K) := log_pos (by linarith)
  rw [eq] at b
  rw [div_le_iff₀ (by unfold surfaceBound; positivity)]
  exact b.trans_eq (by ring)

omit [DecidableEq I] in
theorem strict_facet (a : Facet I) :
    ∃ b : Facet I, b.coeff = a.coeff ∧ ∀ x, accepts b x ↔ a.threshold < score a x := by
  let S := univ.filter fun x => a.threshold < score a x
  by_cases e : S.Nonempty
  · obtain ⟨y,hy,m⟩ := exists_min_image S (score a) e
    refine ⟨⟨a.coeff,score a y⟩,rfl,fun x => ?_⟩
    change score a y ≤ score a x ↔ _
    exact ⟨(mem_filter.mp hy).2.trans_le,fun h => m x (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  refine ⟨⟨a.coeff,a.threshold + 1⟩,rfl,fun x => ?_⟩
  have u : score a x ≤ a.threshold :=
    le_of_not_gt (fun h => e ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  change a.threshold + 1 ≤ score a x ↔ _
  constructor <;> intro h <;> linarith

/-- One weighted family, without any union bound over terms. -/
theorem weighted_erosion [Nonempty Ω] (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (a : T → F → Facet I) (s : T → Finset F) (size : ∀ t, (s t).card ≤ K)
    (nw : ∀ t, 0 ≤ w t) :
    avg (fun ω => ∑ t, w t * erosion (hit (a t) (s t)) (D ω)) ≤
      (∑ t, w t) * menuPrice (Fintype.card I) K q H h δ := by
  rw [avg_sum,sum_mul]; apply sum_le_sum; intro t _
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (menu_erosion menu hd hp hm hk _ _ (size t)) (nw t)

/-- A changing fiber loses at least half a vote at its starting point.
The completion may depend on that point. -/
theorem unstable_bound (votes : Votes U c w f) (E : Finset I) :
    prob (fun x => ∃ y : (I → Bool), (∀ i ∉ E, x i = y i) ∧ f x ≠ f y) ≤
      2 * ∑ t, w t * erosion (U t) E := by
  simp only [erosion,prob_eq]
  let loss := fun (x : (I → Bool)) (t : T) => ind (U t x ∧ ¬ robust (U t) E x)
  have charge (x : (I → Bool)) :
      ind (∃ y : (I → Bool), (∀ i ∉ E, x i = y i) ∧ f x ≠ f y) ≤
        2 * ∑ t, w t * loss x t := by
    unfold ind; split
    · rename_i h
      obtain ⟨y,agree,ne⟩ := h
      exact vote_drop votes x y ne (fun t => U t x ∧ ¬ robust (U t) E x)
        (fun _ hx hy => ⟨hx,fun r => hy (r y agree)⟩)
    exact mul_nonneg (by norm_num) (sum_nonneg fun t _ => mul_nonneg (votes.nonneg t) (ind_nn _))
  apply (avg_mono charge).trans_eq
  rw [avg_mul,avg_sum]; simp only [avg_mul]; rfl

theorem unstable_menu [Nonempty Ω] (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (a : T → F → Facet I) (s : T → Finset F) (size : ∀ t, (s t).card ≤ K)
    (votes : Votes (fun t => hit (a t) (s t)) c w f) :
    avg (fun ω => prob (fun x => ∃ y : (I → Bool), (∀ i ∉ D ω, x i = y i) ∧ f x ≠ f y)) ≤
      min 1 (2 * ((∑ t, w t) * menuPrice (Fintype.card I) K q H h δ)) := by
  apply le_min
  · apply (avg_mono fun _ => prob_le_one _).trans_eq; rw [avg_const]
  apply (avg_mono fun ω => unstable_bound votes (D ω)).trans
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left
    (weighted_erosion menu hd hp hm hk a s size votes.nonneg) (by norm_num)

#check strict_facet
#print axioms strict_facet
#check weighted_erosion
#print axioms weighted_erosion
#check unstable_menu
#print axioms unstable_menu
#check Menu
#check marking
#print axioms marking
#check few_bound
#print axioms few_bound
#check tail_erosion
#print axioms tail_erosion
#check surface
#print axioms surface
#check menu_erosion
#print axioms menu_erosion
#check increment_erosion
#print axioms increment_erosion
#check influence_votes
#print axioms influence_votes
#check necessary_influence
#print axioms necessary_influence
#check parity_price
#print axioms parity_price
end
end LeakyCovers.FacetErosion
