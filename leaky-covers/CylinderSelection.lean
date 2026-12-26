module

public import CylinderMixing

@[expose] public section
noncomputable section
namespace LeakyCovers.CylinderSelection
open Finset FacetErosion CylinderMixing
open scoped Classical

/-! One common indexed list of queries suffices for every surviving cut.
The selector sees only the coordinates and answers, never the hidden marks. -/

variable {I L U Ω B P : Type*}

private theorem mono {A : Type*} [Fintype A] {u v : A → ℝ} (h : ∀ x, u x ≤ v x) :
    avg u ≤ avg v := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private theorem constAvg {A : Type*} [Fintype A] [Nonempty A] (s : ℝ) :
    avg (fun _ : A => s) = s := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem plusAvg {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp only [avg,sum_add_distrib,add_div]

private theorem prodAvg {A C : Type*} [Fintype A] [Fintype C] (v : A × C → ℝ) :
    avg v = avg fun a => avg fun b => v (a,b) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,
    ← sum_mul,mul_inv_rev,mul_assoc]

section Majority
variable [Fintype B] [Fintype P]

/-- Number of errors in column y if its prediction is b. -/
def errors (π : B → P) (ans : B → Bool) (y : P) (b : Bool) : ℕ :=
  ∑ j, if π j = y then if b = ans j then 0 else 1 else 0

/-- Strictly prefer the prediction true; ties (even empty columns) give false. -/
def majority (π : B → P) (ans : B → Bool) (y : P) : Bool :=
  decide (errors π ans y true < errors π ans y false)

def score (π : B → P) (ans : B → Bool) (p : P → Bool) : ℕ :=
  ∑ j, if p (π j) = ans j then 0 else 1

private theorem group_score (π : B → P) (ans : B → Bool) (p : P → Bool) :
    score π ans p = ∑ y, errors π ans y (p y) := by
  unfold errors score
  rw [sum_comm]
  simp

theorem majority_best (π : B → P) (ans : B → Bool) (p : P → Bool) :
    score π ans (majority π ans) ≤ score π ans p := by
  rw [group_score,group_score]
  apply sum_le_sum; intro y _
  unfold majority
  by_cases h : errors π ans y true < errors π ans y false
  · cases p y <;> simp [h,h.le]
  · cases p y <;> simp [h,le_of_not_gt h]

omit [Fintype P] in
theorem score_eq (π : B → P) (ans : B → Bool) (p : P → Bool) :
    avg (fun j => ind (p (π j) ≠ ans j)) = (score π ans p : ℝ) / Fintype.card B := by
  simp only [avg,score,Nat.cast_sum]
  congr 1
  apply sum_congr rfl; intro j _
  by_cases h : p (π j) = ans j <;> simp [ind,h]

omit [Fintype P] in
theorem score_le (π : B → P) (ans : B → Bool) (p : P → Bool) :
    score π ans p ≤ Fintype.card B := by
  calc
    _ ≤ ∑ _ : B, (1:ℕ) := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

/-- Compare with both constant fillings of the hidden uncertified cells.
No assumption on the sample occupancies is needed here. -/
theorem majority_loss (π : B → P) (ans : B → Bool) (mark : P → Option Bool)
    (valid : ∀ j b, mark (π j) = some b → ans j = b) :
    2 * ((score π ans (majority π ans) : ℝ) / Fintype.card B) ≤
      avg fun j => ind (mark (π j) = none) := by
  let p (b : Bool) (y : P) := (mark y).getD b
  have h (b : Bool) : (score π ans (majority π ans) : ℝ) / Fintype.card B ≤
      avg fun j => ind (p b (π j) ≠ ans j) := by
    rw [score_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (majority_best π ans (p b))) (by positivity)
  rw [two_mul]
  apply (add_le_add (h false) (h true)).trans
  rw [← plusAvg]
  apply mono; intro j
  unfold p
  cases e : mark (π j) with
  | none => cases ans j <;> norm_num [ind]
  | some b => simp [valid j b e,ind]

end Majority

variable [Fintype I] [DecidableEq I]

abbrev Block (D : Finset I) := Word ↥D
abbrev Column (D : Finset I) := Block Dᶜ

def readBits (D : Finset I) (x : Word I) : Block D := fun i => x i

def outside (D : Finset I) (x : Word I) : Column D := readBits Dᶜ x

def extend (D : Finset I) : Block D →+ Word I where
  toFun x i := if h : i ∈ D then x ⟨i,h⟩ else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases h : i ∈ D <;> simp [h]

/-- Each erased block must supply every syndrome with zero exterior. -/
def Survives (M : Word I →+ Word L) (D : Finset I) :=
  ∀ s, ∃ x : Word I, (∀ i ∉ D, x i = 0) ∧ M x = s

private def blockMap (M : Word I →+ Word L) (D : Finset I) := M.comp (extend D)

omit [Fintype I] in
private theorem full {M : Word I →+ Word L} {D : Finset I} (h : Survives M D) (E : Finset I) :
    Full (blockMap M (D \ E)) (blockMap M (D ∩ E)) := by
  intro s
  obtain ⟨x,hx,rfl⟩ := h s
  refine ⟨readBits (D \ E) x,readBits (D ∩ E) x,?_⟩
  simp only [blockMap,AddMonoidHom.comp_apply,← map_add]
  apply congrArg M; funext i
  by_cases hd : i ∈ D <;> by_cases he : i ∈ E <;> simp [extend,readBits,hd,he,hx]

private def join (D E : Finset I) (c : Column (D ∪ E)) (x : Block (E \ D))
    (y : Block (D \ E)) (t : Block (D ∩ E)) : Word I :=
  extend _ c + extend _ x + extend _ y + extend _ t

private def split (D E : Finset I) :
    Word I ≃ Column (D ∪ E) × Block (E \ D) × Block (D \ E) × Block (D ∩ E) where
  toFun v := (outside _ v,readBits _ v,readBits _ v,readBits _ v)
  invFun z := join D E z.1 z.2.1 z.2.2.1 z.2.2.2
  left_inv v := by
    funext i
    by_cases hd : i ∈ D <;> by_cases he : i ∈ E <;> simp [join,extend,outside,readBits,hd,he]
  right_inv := by
    rintro ⟨c,x,y,t⟩
    refine Prod.ext (funext ?_) (Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext ?_)))
    · intro i
      have h := mem_compl.mp i.property
      simp only [mem_union,not_or] at h
      simp [outside,readBits,join,extend,h.1,h.2]
    · intro i
      have h := mem_sdiff.mp i.property
      simp [readBits,join,extend,h.1,h.2]
    · intro i
      have h := mem_sdiff.mp i.property
      simp [readBits,join,extend,h.1,h.2]
    · intro i
      have h := mem_inter.mp i.property
      simp [readBits,join,extend,h.1,h.2]

private theorem split_avg (D E : Finset I) (F : Word I → ℝ) :
    avg F = avg fun c => avg fun x => avg fun y => avg fun t => F (join D E c x y t) := by
  have reindex : avg F = avg (fun z => F ((split D E).symm z)) := by
    rw [avg,avg,Equiv.sum_comp,Fintype.card_congr (split D E)]
  rw [reindex]; simp only [prodAvg]; rfl

private theorem left_col (D E : Finset I) (c : Column (D ∪ E)) (x : Block (E \ D))
    (y : Block (D \ E)) (t : Block (D ∩ E)) :
    outside D (join D E c x y t) = outside D (join D E c x 0 0) := by
  funext i
  simp [outside,readBits,join,extend,mem_compl.mp i.property]

private theorem right_col (D E : Finset I) (c : Column (D ∪ E)) (x : Block (E \ D))
    (y : Block (D \ E)) (t : Block (D ∩ E)) :
    outside E (join D E c x y t) = outside E (join D E c 0 y 0) := by
  funext i
  simp [outside,readBits,join,extend,mem_compl.mp i.property]

variable [Fintype L] [Fintype U]

/-- A single sample, with repeated syndromes preserved via U. -/
def queries (M : Word I →+ Word L) (S : U → Word L) :=
  univ.filter fun z : Word I × U => M z.1 = S z.2

abbrev Query (M : Word I →+ Word L) (S : U → Word L) := ↥(queries M S)

def input {M : Word I →+ Word L} {S : U → Word L} (j : Query M S) : Word I := j.val.1

def weighted (M : Word I →+ Word L) (S : U → Word L) (F : Word I → ℝ) :=
  avg fun x => density S (M x) * F x

private theorem split_sample (M : Word I →+ Word L) (S : U → Word L)
    (D E : Finset I) (F : Word I → ℝ) :
    weighted M S F =
      avg fun c : Column (D ∪ E) =>
        sample S (blockMap M (E \ D)) (blockMap M (D \ E)) (blockMap M (D ∩ E))
          (M (extend _ c)) (fun x y t => F (join D E c x y t)) := by
  rw [weighted,split_avg D E]
  simp only [sample,join,map_add,blockMap,AddMonoidHom.comp_apply]

private theorem raw (M : Word I →+ Word L) (S : U → Word L) (F : Word I → ℝ) :
    weighted M S F =
      (Fintype.card (Word L) : ℝ) *
        ((∑ z : Query M S, F (input z)) / Fintype.card (Word I × U)) := by
  have eq : (∑ z : Query M S, F (input z)) = ∑ z ∈ queries M S, F z.1 :=
    sum_coe_sort (queries M S) (fun z => F z.1)
  rw [eq,queries,sum_filter]
  change _ = _ * avg (fun z : Word I × U => if M z.1 = S z.2 then F z.1 else 0)
  have atom (x : Word I) (u : U) :
      (if M x = S u then F x else 0) = ind (M x = S u) * F x := by simp [ind,ite_mul]
  rw [prodAvg]
  have step (x : Word I) :
      avg (fun u => ind (M x = S u) * F x) = avg (fun u => ind (M x = S u)) * F x := by
    simp only [avg,← sum_mul,div_eq_mul_inv]; rw [mul_right_comm]
  simp only [weighted,density,atom,step,mul_assoc]
  simp only [avg,← mul_sum,mul_div_assoc]

variable [Nonempty U] {M : Word I →+ Word L} {S : U → Word L} {D E : Finset I}
  {η e : ℝ}

omit [Fintype I] [Fintype L] in
private theorem full_left (hE : Survives M E) (D : Finset I) :
    Full (blockMap M (E \ D)) (blockMap M (D ∩ E)) := by
  rw [inter_comm]; exact full hE D

private theorem marginal_col (hD : Survives M D) (S : U → Word L) (r : Column D → ℝ) :
    weighted M S (fun x => r (outside D x)) = avg fun x => r (outside D x) := by
  have trivialBias : SmallBias S 1 := by
    intro a ha
    unfold bias
    rw [avg,abs_div,show |(Fintype.card U : ℝ)| = Fintype.card U by simp]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (abs_sum_le_sum_abs _ _).trans
    have one (s : Word L) : |parity a s| = 1 := by
      rw [parity,Finset.abs_prod]
      exact prod_eq_one fun i _ => by split <;> norm_num
    simp [one]
  let g (c : Column (D ∪ D)) (y : Block (D \ D)) := r (outside D (join D D c 0 y 0))
  have eq (c x y t) : r (outside D (join D D c x y t)) = g c y := by
    rw [right_col]
  rw [split_sample M S D D,split_avg D D]
  simp only [eq,marginal (full_left hD D) (full hD D) zero_le_one trivialBias,constAvg]

theorem query_law (hD : Survives M D) (S : U → Word L) :
    Fintype.card (Word L) * Fintype.card (Query M S) = Fintype.card (Word I × U) ∧
    ∀ F : Word I → ℝ, weighted M S F = avg (fun j : Query M S => F (input j)) := by
  have h := marginal_col hD S (fun _ => 1)
  rw [raw,constAvg] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_div_assoc] at h
  have size := (div_eq_one_iff_eq (by positivity : (Fintype.card (Word I × U) : ℝ) ≠ 0)).mp h
  refine ⟨by exact_mod_cast size, fun F => ?_⟩
  rw [raw,← size,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Count includes every indexed occurrence, with no factor for the menu. -/
theorem query_count (hD : Survives M D) (S : U → Word L)
    (dim : Fintype.card L ≤ Fintype.card I) :
    Fintype.card (Query M S) = 2 ^ (Fintype.card I - Fintype.card L) * Fintype.card U := by
  have size := (query_law hD S).1
  simp only [Word,Fintype.card_fun,ZMod.card,Fintype.card_prod] at size
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ Fintype.card L)
  rw [size,← mul_assoc,mul_comm (2 ^ Fintype.card L),Nat.pow_sub_mul_pow _ dim]

theorem query_budget (hD : Survives M D) (S : U → Word L) {s q : ℕ} (hq : D.card = q)
    (dim : Fintype.card L = q - s) :
    Fintype.card (Query M S) ≤ 2 ^ (Fintype.card I - q) * 2 ^ s * Fintype.card U := by
  have h := card_le_univ D
  rw [query_count hD S (by omega),← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

def Valid (F : Word I → Bool) (D : Finset I) (g : Column D → Option Bool) :=
  ∀ x b, g (outside D x) = some b → F x = b

def missing (D : Finset I) (g : Column D → Option Bool) :=
  avg fun x => ind (g (outside D x) = none)

def loss (F : Word I → Bool) (D : Finset I) (p : Column D → Bool) :=
  avg fun x => ind (p (outside D x) ≠ F x)

/-- Direct two-cut transfer for coordinate projections of a single matrix
and one labeled sample. In particular no pair-dependent oracle is used. -/
theorem transfer (hD : Survives M D) (hE : Survives M E)
    (hn : 0 ≤ η) (hlt : η < 1) (small : SmallBias S η)
    (F : Word I → Bool) (p : Column D → Bool) (g : Column E → Option Bool) (v : Valid F E g) :
    loss F D p ≤ (missing E g +
      avg (fun j : Query M S => ind (p (outside D (input j)) ≠ F (input j)))) / (1-η) := by
  let f' := fun c x => p (outside D (join D E c x 0 0))
  let g' := fun c y => g (outside E (join D E c 0 y 0))
  let F' := fun c x y t => F (join D E c x y t)
  have vp (c x y t) : p (outside D (join D E c x y t)) = f' c x := by rw [left_col]
  have vg (c x y t) : g (outside E (join D E c x y t)) = g' c y := by rw [right_col]
  have valid : ∀ c y b, g' c y = some b → ∀ x t, F' c x y t = b :=
    fun c y b h x t => v _ _ ((vg c x y t).trans h)
  rw [loss,missing,split_avg D E,split_avg D E (fun x => ind (g (outside E x) = none)),
    ← (query_law hD S).2 (fun x => ind (p (outside D x) ≠ F x)), split_sample M S D E]
  simp only [vp,vg,constAvg]
  exact hidden_error (full_left hE D) (full hD E) hn hlt small (fun c => M (extend _ c)) f' g' F' valid

private def splitOne (D : Finset I) : Word I ≃ Column D × Block D where
  toFun x := (outside D x,readBits D x)
  invFun z := extend _ z.1 + extend _ z.2
  left_inv x := by
    funext i; by_cases h : i ∈ D <;> simp [outside,readBits,extend,h]
  right_inv := by
    rintro ⟨y,t⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [outside,readBits,extend,mem_compl.mp i.property]
    · simp [readBits,extend,i.property]

theorem uniform_exterior (D : Finset I) (r : Column D → ℝ) :
    avg (fun x => r (outside D x)) = avg r := by
  have e : avg (fun x => r (outside D x)) = avg (fun z : Column D × Block D => r z.1) := by
    rw [avg,avg,← Equiv.sum_comp (splitOne D) (fun z => r z.1),Fintype.card_congr (splitOne D)]
    rfl
  rw [e,prodAvg]; simp only [constAvg]

def key (D : Finset I) (j : Query M S) := outside D (input j)

theorem empirical_columns (hD : Survives M D) (S : U → Word L) (r : Column D → ℝ) :
    avg (fun j : Query M S => r (key D j)) = avg r := by
  rw [← uniform_exterior D,← marginal_col hD S,(query_law hD S).2]
  rfl

/-- Each column receives the same positive number of queries. -/
theorem occupancy (hD : Survives M D) (S : U → Word L) (y : Column D)
    (dim : Fintype.card L ≤ D.card) :
    (univ.filter (fun j : Query M S => key D j = y)).card =
      2 ^ (D.card - Fintype.card L) * Fintype.card U := by
  have hn := card_le_univ D
  have h := empirical_columns hD S (fun z => ind (z = y))
  have lhs : (∑ j : Query M S, ind (key D j = y)) =
      ((univ.filter (fun j : Query M S => key D j = y)).card : ℝ) := by
    calc
      _ = ∑ _j ∈ univ.filter (fun j : Query M S => key D j = y), (1:ℝ) := by
        rw [sum_filter]; apply sum_congr rfl; intro i _
        by_cases h' : key D i = y <;> simp [ind,h']
      _ = _ := by simp
  rw [avg,avg,lhs] at h
  have rhs : (∑ z, ind (z = y)) = 1 := by
    rw [sum_eq_single y]
    · simp [ind]
    · intro z _ hz; simp [ind,hz]
    · simp
  have sz : Fintype.card (Column D) = 2 ^ (Fintype.card I - D.card) := by
    simp [Column,Block,Word,ZMod.card]
  rw [rhs,sz,query_count hD S (dim.trans hn)] at h
  have p : Fintype.card I - Fintype.card L =
      (Fintype.card I - D.card) + (D.card - Fintype.card L) := by omega
  rw [p,pow_add,mul_assoc] at h
  have t := (div_eq_div_iff (by positivity) (by positivity)).mp h
  rw [one_mul,Nat.cast_mul,mul_comm] at t
  exact_mod_cast mul_left_cancel₀ (by positivity) t

/-- These two functions only use the common answer vector, not the target. -/
def candidate (D : Finset I) (ans : Query M S → Bool) := majority (key D) ans

def tally (D : Finset I) (ans : Query M S → Bool) :=
  score (key D) ans (candidate D ans)

omit [Nonempty U] in
/-- Computing a tally after grouping keys only requires the two counts
per group, with precisely the same tie convention as the printed table. -/
theorem grouped (D : Finset I) (ans : Query M S → Bool) :
    tally D ans = ∑ y, min (errors (key D) ans y false) (errors (key D) ans y true) := by
  rw [tally,group_score]
  apply sum_congr rfl; intro y _
  unfold candidate majority
  by_cases h : errors (key D) ans y true < errors (key D) ans y false
  · simp [h,min_eq_right h.le]
  · simp [h,min_eq_left (le_of_not_gt h)]

private theorem candidate_loss (hD : Survives M D) (S : U → Word L) (F : Word I → Bool)
    (g : Column D → Option Bool) (v : Valid F D g) :
    2 * ((tally D (fun j : Query M S => F (input j)) : ℝ) / Fintype.card (Query M S)) ≤
      missing D g := by
  rw [missing,uniform_exterior D (fun y => ind (g y = none)),← empirical_columns hD S]
  exact majority_loss (key D) (fun j => F (input j)) g fun j b => v (input j) b

variable [Fintype Ω] [Nonempty Ω]

theorem minimizers (c : Ω → ℕ) : (univ.filter fun i => ∀ j, c i ≤ c j).Nonempty := by
  obtain ⟨i,hi,h⟩ := exists_min_image univ c univ_nonempty
  exact ⟨i,mem_filter.mpr ⟨hi,fun j => h j (mem_univ _)⟩⟩

variable [LinearOrder Ω]

def firstBest (c : Ω → ℕ) := (univ.filter fun i => ∀ j, c i ≤ c j).min' (minimizers c)

def winner (cuts : Ω → Finset I) (ans : Query M S → Bool) :=
  firstBest fun i => tally (cuts i) ans

omit [Nonempty U] in
theorem optimal (cuts : Ω → Finset I) (ans : Query M S → Bool) :
    let i := winner cuts ans
    (∀ j, tally (cuts i) ans ≤ tally (cuts j) ans) ∧
    ∀ j, tally (cuts j) ans = tally (cuts i) ans → i ≤ j := by
  let c := fun i => tally (cuts i) ans
  have best : ∀ j, c (firstBest c) ≤ c j := (mem_filter.mp (min'_mem _ (minimizers c))).2
  refine ⟨best,fun j tie => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,fun k => ?_⟩)⟩
  exact tie.le.trans (best k)

/-- Selection from a nonempty menu of survivors. Repeated cuts retain
their distinct occurrence indices both in the average and for breaking ties. -/
theorem survivors (cuts : Ω → Finset I) (rank : ∀ i, Survives M (cuts i))
    (hn : 0 ≤ η) (hlt : η < 1) (small : SmallBias S η)
    (F : Word I → Bool) (g : ∀ i, Column (cuts i) → Option Bool)
    (v : ∀ i, Valid F (cuts i) (g i)) :
    let ans := fun j : Query M S => F (input j)
    let W := cuts (winner cuts ans)
    loss F W (candidate W ans) ≤
      3 * avg (fun i => missing (cuts i) (g i)) / (2 * (1-η)) := by
  intro ans W
  let a := (tally W ans : ℝ) / Fintype.card (Query M S)
  let u (i : Ω) := missing (cuts i) (g i)
  have emp : 2 * a ≤ avg u := by
    apply (constAvg (A := Ω) _).symm.trans_le
    apply mono; intro i
    apply le_trans _ (candidate_loss (rank i) S F _ (v i))
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((optimal cuts ans).1 i)) (by positivity)) (by norm_num)
  have bound (i : Ω) : loss F W (candidate W ans) * (1-η) ≤ u i + a := by
    have b := transfer (rank (winner cuts ans)) (rank i) hn hlt small F (candidate W ans) _ (v i)
    apply (le_div_iff₀ (sub_pos.mpr hlt)).mp
    have eq := score_eq (key W) ans (candidate W ans)
    unfold a tally
    rw [← eq]
    exact b
  have total := (constAvg _).symm.trans_le (mono bound)
  rw [plusAvg,constAvg] at total
  apply (le_div_iff₀ (by have := sub_pos.mpr hlt; positivity)).mpr
  change _ ≤ 3 * avg u
  linarith only [emp,total]

/-- Cut validity is needed only for the surviving occurrences. The selector
does not see the hidden marks, the original ambiguity e, or the target except
through the one common answer vector. -/
theorem selected (cuts : Ω → Finset I) (R : Finset Ω) [Nonempty ↥R]
    (rank : ∀ i ∈ R, Survives M (cuts i))
    (kept : (1-η) * Fintype.card Ω ≤ (R.card:ℝ))
    (hn : 0 ≤ η) (hlt : η < 1) (small : SmallBias S η)
    (F : Word I → Bool) (g : ∀ i, Column (cuts i) → Option Bool)
    (v : ∀ i ∈ R, Valid F (cuts i) (g i))
    (budget : avg (fun i => missing (cuts i) (g i)) ≤ e) :
    let ans := fun j : Query M S => F (input j)
    let menu := fun i : ↥R => cuts i.val
    let W := menu (winner menu ans)
    loss F W (candidate W ans) ≤ 3 * e / (2 * (1-η)^2) := by
  intro ans menu W
  let u (i : Ω) := missing (cuts i) (g i)
  have nn (i : Ω) : 0 ≤ u i := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg; intro x _
    unfold ind; split <;> norm_num
  have he : 0 ≤ e := (show 0 ≤ avg u from
    div_nonneg (sum_nonneg fun i _ => nn i) (by positivity)).trans budget
  have total : ∑ i ∈ R, u i ≤ e * Fintype.card Ω :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => nn i)).trans
      ((div_le_iff₀ (by positivity)).mp budget)
  have pos := sub_pos.mpr hlt
  have rpos : (0 : ℝ) < R.card := by rw [← Fintype.card_coe]; positivity
  have paid : avg (fun i : ↥R => u i.val) ≤ e / (1-η) := by
    rw [avg,sum_coe_sort,Fintype.card_coe,div_le_div_iff₀ rpos pos]
    apply (mul_le_mul_of_nonneg_right total pos.le).trans
    exact (show e * Fintype.card Ω * (1-η) = e * ((1-η) * Fintype.card Ω) by ring).trans_le
      (mul_le_mul_of_nonneg_left kept he)
  apply (survivors menu (fun i => rank i.val i.property) hn hlt small F
    (fun i => g i.val) (fun i => v i.val i.property)).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ) ≤ 3))
    (by positivity : (0:ℝ) ≤ 2 * (1-η))).trans_eq
  rw [← mul_div_assoc,← div_mul_eq_div_div, sq]
  ring

/-- Output length and bit capacities for every per-column count and the
whole empirical tally. The parameter b bounds the syndrome-list length
by 2^b. The full answer vector is reusable for all menu indices. -/
theorem bit_budget (hD : Survives M D) (ans : Query M S → Bool)
    {s b q : ℕ} (hq : D.card = q) (dim : Fintype.card L = q - s)
    (hu : Fintype.card U ≤ 2 ^ b) :
    Fintype.card (Column D) = 2 ^ (Fintype.card I - q) ∧
    (∀ y d, errors (key D) ans y d < 2 ^ (s + b + 1)) ∧
    tally D ans < 2 ^ (Fintype.card I - q + s + b + 1) := by
  refine ⟨by simp [Column,Block,Word,ZMod.card,hq],fun y d => ?_,?_⟩
  · have n := occupancy hD S y (by omega)
    have limit : errors (key D) ans y d ≤
        (univ.filter (fun j : Query M S => key D j = y)).card := by
      calc
        _ ≤ ∑ _j ∈ univ.filter (fun j : Query M S => key D j = y), (1:ℕ) := by
          rw [sum_filter]; apply sum_le_sum; intro i _
          split_ifs <;> simp
        _ = _ := by simp
    rw [n] at limit
    apply lt_of_le_of_lt (limit.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D.card - Fintype.card L ≤ s)) hu))
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · apply lt_of_le_of_lt ((score_le (key D) ans (candidate D ans)).trans
      ((query_budget hD S hq dim).trans (Nat.mul_le_mul_left _ hu)))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

#check bit_budget
#print axioms bit_budget
#check majority_best
#print axioms majority_best
#check grouped
#print axioms grouped
#check occupancy
#print axioms occupancy
#check optimal
#print axioms optimal
#check survivors
#print axioms survivors
#check selected
#print axioms selected
#check query_count
#print axioms query_count
#check query_budget
#print axioms query_budget
#check transfer
#print axioms transfer
end LeakyCovers.CylinderSelection
