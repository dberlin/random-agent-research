module

public import PairScore
public import ErosionRates

@[expose] public section
noncomputable section
namespace LeakyCovers.IteratedErosion
open FacetErosion Finset HiddenMedoid
open scoped Classical

/-! Repeated use of a small uniform menu, without sampling surviving inputs.
Ordered histories retain all collisions. Their current union alone controls
which sites are used by the canonical first-available schedule. -/

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem avg_prod (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,← sum_mul,mul_inv_rev,mul_assoc]

private theorem avg_equiv (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg,Equiv.sum_comp,Fintype.card_congr e]; rfl

private theorem exchange (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]; rw [sum_comm,mul_right_comm]

private theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem constAvg [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem addAvg (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp only [avg,sum_add_distrib,add_div]

private theorem mulAvg (a : ℝ) (f : X → ℝ) :
    avg (fun x => a*f x) = a*avg f := by simp only [avg,← mul_sum,mul_div_assoc]

private theorem sumAvg (f : X → Y → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  simp only [avg,div_eq_mul_inv,sum_mul]; rw [sum_comm]

variable {I J F Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Ω] [Nonempty Ω] {q H h K L : ℕ} {δ : ℝ} {D : Ω → Finset J}

/-- Replace only the selected sites by an independent pool assignment. -/
def splice {U V : Type*} (j : V ↪ U) (z : U → Bool) (x : V → Bool) (i : U) :=
  if e : ∃ k, j k = i then x (Classical.choose e) else z i

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem selected (j : J ↪ I) (z : I → Bool) (x : J → Bool) (k : J) :
    splice j z x (j k) = x k := by
  have e : ∃ r, j r = j k := ⟨k,rfl⟩
  unfold splice
  rw [dite_eq_left e,j.injective (Classical.choose_spec e)]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem pinned (j : J ↪ I) (z : I → Bool) (x : J → Bool)
    (i : I) (hi : i ∉ univ.map j) : splice j z x i = z i := by
  have e : ¬ ∃ k, j k = i := by simpa using hi
  simp [splice,e]

theorem fair_splice (j : J ↪ I) (f : (I → Bool) → ℝ) :
    avg f = avg (fun z => avg (fun x => f (splice j z x))) := by
  let swap := fun t : (I → Bool) × (J → Bool) => (splice j t.1 t.2,t.1 ∘ j)
  have inv : Function.Involutive swap := by
    rintro ⟨z,x⟩
    refine Prod.ext (funext fun i => ?_) (funext fun k => selected j z x k)
    change splice j (splice j z x) (z ∘ j) i = z i
    by_cases h : i ∈ univ.map j
    · obtain ⟨k,_,rfl⟩ := mem_map.mp h; rw [selected]; rfl
    · rw [pinned _ _ _ _ h,pinned _ _ _ _ h]
  have eq := avg_equiv (inv.toPerm _) (fun t => f t.1)
  rw [avg_prod,avg_prod (fun t => f t.1)] at eq
  simp only [constAvg] at eq
  exact eq.symm

def freeze (j : J ↪ I) (z : I → Bool) (a : Facet I) : Facet J :=
  ⟨a.coeff ∘ j,a.threshold - ∑ i ∈ univ \ univ.map j, if z i then a.coeff i else 0⟩

omit [DecidableEq J] in
private theorem freeze_hit (j : J ↪ I) (z : I → Bool) (a : F → Facet I)
    (s : Finset F) (x : J → Bool) :
    hit a s (splice j z x) ↔ hit (fun r => freeze j z (a r)) s x := by
  unfold hit
  apply forall_congr'; intro r; apply forall_congr'; intro _
  unfold accepts FacetErosion.score
  rw [← sum_sdiff (subset_univ (univ.map j)),sum_map]
  have eq : (∑ i ∈ univ \ univ.map j, if splice j z x i then (a r).coeff i else 0) =
      ∑ i ∈ univ \ univ.map j, if z i then (a r).coeff i else 0 := by
    apply sum_congr rfl; intro i hi; rw [pinned _ _ _ _ (mem_sdiff.mp hi).2]
  simp only [eq,selected,freeze,Function.comp_apply,sub_le_iff_le_add]
  rw [add_comm]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem splice_robust (j : J ↪ I) (z : I → Bool) (P : (I → Bool) → Prop)
    (R : Finset J) (x : J → Bool) :
    robust P (R.map j) (splice j z x) ↔ robust (fun y => P (splice j z y)) R x := by
  constructor
  · intro b y hy; apply b; intro i hi
    by_cases e : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := e
      rw [selected,selected]
      exact hy k (fun h => hi (mem_map.mpr ⟨k,h,rfl⟩))
    simp [splice,e]
  intro b y hy
  have t : P (splice j z (y ∘ j)) := by
    apply b; intro k hk
    rw [← selected j z x k]
    exact hy (j k) (by simpa using hk)
  have eq : splice j z (y ∘ j) = y := by
    funext i
    by_cases e : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := e; rw [selected]; rfl
    have l : i ∉ R.map j := by
      intro u; obtain ⟨k,_,w⟩ := mem_map.mp u; exact e ⟨k,w⟩
    simpa [splice,e] using hy i l
  rwa [eq] at t

def inside (j : J ↪ I) (E : Finset I) := univ.filter fun k => j k ∈ E
def outside (j : J ↪ I) (E : Finset I) := E \ univ.map j

omit [Fintype I] [DecidableEq J] in
private theorem split_erased (j : J ↪ I) (E : Finset I) :
    E = outside j E ∪ (inside j E).map j := by
  ext i
  by_cases e : ∃ k, j k = i
  · obtain ⟨k,rfl⟩ := e; simp [outside,inside]
  have t : i ∉ (inside j E).map j := by
    intro u; obtain ⟨k,_,w⟩ := mem_map.mp u; exact e ⟨k,w⟩
  simp [outside,t,e]

/-- Restrict an already eroded conjunction off the pool, then pin the
outside values. Any previously erased sites inside the pool remain erased. -/
def localFacet (j : J ↪ I) (E : Finset I) (z : I → Bool) (a : Facet I) :=
  freeze j z (FacetErosion.restrict a (outside j E))

omit [DecidableEq J] in
private theorem local_hit (j : J ↪ I) (E : Finset I) (z : I → Bool)
    (a : F → Facet I) (s : Finset F) (R : Finset J) (x : J → Bool) :
    robust (hit a s) (outside j E ∪ R.map j) (splice j z x) ↔
      robust (hit (fun r => localFacet j E z (a r)) s) R x := by
  rw [robust_union,splice_robust]
  simp only [robust_iff,freeze_hit,localFacet]

/-- Conditional on an arbitrary history (not a surviving hit), charge
only the *new* erosion. This statement even permits a pool that overlaps
the old union, and is uniform in both the pinning and the old cut. -/
theorem pool_increment (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (a : F → Facet I) (s : Finset F)
    (size : s.card ≤ K) (j : J ↪ I) (E : Finset I) :
    avg (fun ω => prob (fun x => robust (hit a s) E x ∧
      ¬ robust (hit a s) (E ∪ (D ω).map j) x)) ≤ menuPrice (Fintype.card J) K q H h δ := by
  let U := fun z => hit (fun r => localFacet j E z (a r)) s
  let g := fun ω z => prob (fun x => robust (U z) (inside j E) x ∧
    ¬ robust (U z) (inside j E ∪ D ω) x)
  have eq (ω : Ω) : prob (fun x => robust (hit a s) E x ∧
      ¬ robust (hit a s) (E ∪ (D ω).map j) x) = avg (g ω) := by
    rw [prob_eq,fair_splice j]
    apply congrArg avg; funext z
    unfold g U; rw [prob_eq]
    apply congrArg avg; funext x
    have u := local_hit j E z a s (inside j E) x
    have b := local_hit j E z a s (inside j E ∪ D ω) x
    rw [map_union,← union_assoc,← split_erased] at b
    rw [← split_erased] at u
    rw [u,b]
  simp only [eq]
  rw [exchange g]
  apply (mono _).trans_eq (constAvg _)
  exact fun z => increment_erosion menu hd hp hm hk (fun r => localFacet j E z (a r)) s size _

/-- The classical probability of losing a hit telescopes exactly. -/
theorem erosion_union (P : (I → Bool) → Prop) (E A : Finset I) :
    erosion P (E ∪ A) = erosion P E +
      prob (fun x => robust P E x ∧ ¬ robust P (E ∪ A) x) := by
  simp only [erosion,prob_eq,← addAvg]
  apply congrArg avg; funext x
  have p : robust P E x → P x := fun b => b x (fun _ _ => rfl)
  have e : robust P (E ∪ A) x → robust P E x := by
    intro b y hy; exact b y (fun i hi => hy i (fun z => hi (mem_union.mpr (.inl z))))
  unfold ind; split_ifs <;> norm_num <;> tauto

/-- Histories are finite functions, not a finset of unions. -/
abbrev History (Ω : Type*) (L : ℕ) := Fin L → Ω

def run (D : Ω → Finset J) (policy : List Ω → Finset I → (J ↪ I)) :
    (L : ℕ) → List Ω → Finset I → History Ω L → Finset I
  | 0, _, E, _ => E
  | l+1, p, E, w =>
    run D policy l (w 0 :: p) (E ∪ (D (w 0)).map (policy p E)) (Fin.tail w)

def cut (D : Ω → Finset J) (policy : List Ω → Finset I → (J ↪ I))
    (w : History Ω L) := run D policy L [] ∅ w

def Fresh (policy : List Ω → Finset I → (J ↪ I)) :=
  ∀ (p : List Ω) (E : Finset I), E.card + Fintype.card J ≤ Fintype.card I →
    ∀ k, policy p E k ∉ E

variable {policy : List Ω → Finset I → (J ↪ I)}

omit [Nonempty Ω] in
theorem run_size (menu : Menu D q H h δ) (fresh : Fresh policy) (L : ℕ)
    (p : List Ω) (E : Finset I) (room : E.card + q*L + Fintype.card J ≤ Fintype.card I)
    (w : History Ω L) : (run D policy L p E w).card = E.card + q*L := by
  induction L generalizing E p with
  | zero => simp [run]
  | succ l ih =>
    let A := (D (w 0)).map (policy p E)
    rw [Nat.mul_succ] at room ⊢
    have dis : Disjoint E A := by
      apply disjoint_left.mpr; intro i hi ha
      obtain ⟨k,_,rfl⟩ := mem_map.mp ha
      exact fresh p E (by omega) k hi
    have c : (E ∪ A).card = E.card + q := by
      rw [card_union_of_disjoint dis]; simp [A,menu.size]
    rw [run,ih _ (E ∪ A) (by omega),c]; omega

omit [Nonempty Ω] in
theorem cut_size (menu : Menu D q H h δ) (fresh : Fresh policy)
    (room : q*L + Fintype.card J ≤ Fintype.card I) (w : History Ω L) :
    (cut D policy w).card = q*L := by
  simpa [cut] using run_size menu fresh L [] ∅ (by simpa using room) w

omit [Nonempty Ω] in
private theorem history_avg (f : History Ω (L+1) → ℝ) :
    avg f = avg (fun ω : Ω => avg (fun w : History Ω L => f (Fin.cons ω w))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (L+1) => Ω)) f,avg_prod]
  rfl

/-- Conditional on every ordered prefix, the future is the uniform
product of menu occurrences. Only the room/size lemmas require freshness. -/
theorem run_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (a : F → Facet I) (s : Finset F)
    (size : s.card ≤ K) (policy : List Ω → Finset I → (J ↪ I))
    (L : ℕ) (p : List Ω) (E : Finset I) :
    avg (fun w : History Ω L => erosion (hit a s) (run D policy L p E w)) ≤
      erosion (hit a s) E + L*menuPrice (Fintype.card J) K q H h δ := by
  induction L generalizing p E with
  | zero => simp [run,constAvg]
  | succ l ih =>
    rw [history_avg]
    let A := fun ω => (D ω).map (policy p E)
    have e (ω : Ω) (w : History Ω l) :
        run D policy (l+1) p E (Fin.cons ω w) = run D policy l (ω :: p) (E ∪ A ω) w := by
      have eq : Fin.tail (α:=fun _ : Fin (l+1) => Ω) (Fin.cons ω w) = w := by
        funext i; simp [Fin.tail]
      rw [run,Fin.cons_zero,eq]
    simp only [e]
    apply (mono fun ω => ih (ω :: p) (E ∪ A ω)).trans
    simp only [erosion_union (hit a s) E,addAvg,constAvg,Nat.cast_succ]
    have b := pool_increment menu hd hp hm hk a s size (policy p E) E
    unfold A
    linarith

theorem iterated_erosion (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (a : F → Facet I) (s : Finset F)
    (size : s.card ≤ K) (policy : List Ω → Finset I → (J ↪ I)) (L : ℕ) :
    avg (fun w : History Ω L => erosion (hit a s) (cut D policy w)) ≤
      L*menuPrice (Fintype.card J) K q H h δ := by
  have z : erosion (hit a s) ∅ = 0 := by
    have eq (x) : robust (hit a s) ∅ x ↔ hit a s x := by
      refine ⟨fun h => h x (fun _ _ => rfl),fun h y hy => ?_⟩
      rwa [← show x = y from funext fun i => hy i (by simp)]
    simp [erosion,prob,eq]
  simpa only [cut,z,zero_add] using run_bound menu hd hp hm hk a s size policy L [] ∅

/-- In an ordered population take ranks `0,...,M-1` in the complement.
The second branch only totalizes the rule for unreachable states. -/
def first {U : Type*} [Fintype U] [LinearOrder U]
    (rank : J ≃ Fin (Fintype.card J)) (fit : Fintype.card J ≤ Fintype.card U)
    (_p : List Ω) (E : Finset U) : J ↪ U :=
  let S := if Fintype.card J ≤ Eᶜ.card then Eᶜ else univ
  have ok : Fintype.card J ≤ S.card := by unfold S; split; assumption; simpa using fit
  (rank.toEmbedding.trans (Fin.castLEEmb ok)).trans (S.orderEmbOfFin rfl).toEmbedding

omit [DecidableEq J] [Nonempty Ω] [Fintype Ω] in
theorem first_fresh {U : Type*} [Fintype U] [LinearOrder U]
    (rank : J ≃ Fin (Fintype.card J)) (fit : Fintype.card J ≤ Fintype.card U) :
    Fresh (Ω:=Ω) (first rank fit) := by
  intro p E room k
  have h : Fintype.card J ≤ Eᶜ.card := by rw [card_compl]; omega
  apply mem_compl.mp
  unfold first
  simp only [h,ite_true,Function.Embedding.trans_apply]
  exact orderEmbOfFin_mem ..

section Votes
variable {G Z : Type*} [Fintype Z]

def ambiguity (f : (I → Bool) → G) (E : Finset I) :=
  prob (fun x => ∃ y, (∀ i ∉ E, x i = y i) ∧ f x ≠ f y)

/-- A witness for a *pre-cut* total mass budget. No such requirement
is placed on the votes surviving a partial history. -/
def Covered (f : (I → Bool) → G) (K : ℕ) (A : ℝ) : Prop :=
  ∃ (T F : Type) (_ : Fintype T) (c : T → G) (w : T → ℝ)
    (a : T → F → Facet I) (s : T → Finset F),
    (∀ t, (s t).card ≤ K) ∧ Votes (fun t => hit (a t) (s t)) c w f ∧ (∑ t, w t) ≤ A

private theorem one_bound (f : (I → Bool) → G) (E : Finset I) : ambiguity f E ≤ 1 := by
  unfold ambiguity prob; rw [div_le_one (by positivity)]
  exact_mod_cast card_le_univ _

theorem ambiguity_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (policy : List Ω → Finset I → (J ↪ I)) (L : ℕ)
    {T : Type*} [Fintype T] {f : (I → Bool) → G} {c : T → G} {w : T → ℝ}
    (a : T → F → Facet I) (s : T → Finset F) (size : ∀ t, (s t).card ≤ K)
    (votes : Votes (fun t => hit (a t) (s t)) c w f) :
    avg (fun u : History Ω L => ambiguity f (cut D policy u)) ≤
      min 1 (2 * ((∑ t, w t) * (L * menuPrice (Fintype.card J) K q H h δ))) := by
  apply le_min
  · exact (mono fun _ => one_bound _ _).trans_eq (constAvg _)
  apply (mono fun u : History Ω L => unstable_bound votes (cut D policy u)).trans
  rw [mulAvg,sumAvg,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum; intro t _
  rw [mulAvg]
  exact mul_le_mul_of_nonneg_left (iterated_erosion menu hd hp hm hk (a t) (s t)
    (size t) policy L) (votes.nonneg t)

theorem column_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (policy : List Ω → Finset I → (J ↪ I)) (L : ℕ)
    (f : Z → (I → Bool) → G) (e : Z → ℝ)
    (col : ∀ z, Column (f z) K (L * menuPrice (Fintype.card J) K q H h δ) (e z)) :
    avg (fun u : History Ω L => avg (fun z => ambiguity (f z) (cut D policy u))) ≤ avg e := by
  rw [exchange]
  apply mono; intro z
  rcases col z with skip | ⟨T,F,inst,c,w,a,s,size,votes,b⟩
  · exact (mono fun _ => one_bound _ _).trans ((constAvg _).trans_le skip)
  exact (ambiguity_bound menu hd hp hm hk policy L a s size votes).trans b

omit [DecidableEq I] in
private theorem budget_column (f : (I → Bool) → G) {A b : ℝ}
    (covered : Covered f K A) (bp : 0 ≤ b) : Column f K b (2*b*A) := by
  obtain ⟨T,F,inst,c,w,a,s,size,votes,mass⟩ := covered
  refine Or.inr ⟨T,F,inst,c,w,a,s,size,votes,(min_le_right ..).trans ?_⟩
  rw [mul_comm (∑ t, w t),← mul_assoc]
  exact mul_le_mul_of_nonneg_left mass (by positivity)

theorem mean_ambiguity (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (policy : List Ω → Finset I → (J ↪ I)) (L : ℕ)
    (f : Z → (I → Bool) → G) (A : Z → ℝ) (col : ∀ z, Covered (f z) K (A z)) :
    avg (fun u : History Ω L => avg (fun z => ambiguity (f z) (cut D policy u))) ≤
      2 * (L * menuPrice (Fintype.card J) K q H h δ) * avg A := by
  rw [← mulAvg]
  apply column_bound menu hd hp hm hk
  exact fun z => budget_column _ (col z) (by unfold menuPrice stepPrice surfaceBound; positivity)

private theorem lift_error (f : Z → (I → Bool) → G) (E : Finset I) :
    disagreement (liftTable f E) (Function.uncurry f) ≤ avg (fun z => ambiguity (f z) E) := by
  rw [disagreement,avg_prod]
  apply mono; intro z
  rw [ambiguity,prob_eq]
  apply mono; intro x
  unfold ind; split_ifs with bad diff
  · exact le_rfl
  · exact (diff ⟨_,fun i hi => (ite_eq_right hi).symm,Ne.symm bad⟩).elim
  · norm_num
  · exact le_rfl

theorem history_medoid (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (policy : List Ω → Finset I → (J ↪ I)) (L : ℕ)
    (f : Z → (I → Bool) → G) (e : Z → ℝ)
    (col : ∀ z, Column (f z) K (L * menuPrice (Fintype.card J) K q H h δ) (e z))
    (u : History Ω L) (best : ∀ v : History Ω L, HiddenMedoid.score (fun x => liftTable f (cut D policy x)) u ≤
      HiddenMedoid.score (fun x => liftTable f (cut D policy x)) v) :
    disagreement (liftTable f (cut D policy u)) (Function.uncurry f) ≤ 2 * avg e := by
  apply (medoid _ (Function.uncurry f) u best).trans
  exact mul_le_mul_of_nonneg_left ((mono fun _ => lift_error _ _).trans
    (column_bound menu hd hp hm hk policy L f e col)) (by norm_num)

end Votes

section Trimmed
open FieldMenu ErosionRates
variable {U Z : Type*} [Fintype U] [LinearOrder U] [Fintype Z] [Field J]
variable (nodes : Fin q ↪ J) (rank : J ≃ Fin (Fintype.card J))
  (fit : Fintype.card J ≤ Fintype.card U)

abbrev Trials (nodes : Fin q ↪ J) (h L : ℕ) := History (Kept nodes h) L

def trimmed (u : Trials nodes h L) : Finset U :=
  IteratedErosion.cut (FieldMenu.cut nodes) (first rank fit) u

private theorem trimmed_menu (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J) :
    Menu (fun c : Kept nodes h => FieldMenu.cut nodes c)
      q H h (headPrice (Fintype.card J) q H h) := by
  obtain ⟨_,_,sz,marg,head⟩ := field_menu nodes hh room
  refine ⟨sz,fun i => ?_,fun A e => ?_⟩
  · rw [prob_filter]; exact marg i
  · rw [prob_filter]; exact head H A e

theorem trimmed_size (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (space : q*L + Fintype.card J ≤ Fintype.card U) (u : Trials nodes h L) :
    (trimmed nodes rank fit u).card = q*L :=
  cut_size (trimmed_menu (H:=0) nodes hh room) (first_fresh rank fit) space u

theorem trimmed_count (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J) (L : ℕ) :
    Nonempty (Trials nodes h L) ∧
    Fintype.card (Trials nodes h L) = Fintype.card (Kept nodes h)^L ∧
    Fintype.card (Trials nodes h L) ≤ (Fintype.card J)^((h+1)*L) := by
  have := kept_nonempty nodes hh room
  have e : Fintype.card (Trials nodes h L) = Fintype.card (Kept nodes h)^L := by
    simp [Trials,History]
  refine ⟨inferInstance,e,?_⟩
  rw [e,pow_mul]; exact Nat.pow_le_pow_left (survival nodes hh room).2 L

def bill (M K q H h L : ℕ) := L * menuPrice M K q H h (headPrice M q H h)

/-- Hidden votes are never used to compare two candidate histories. -/
def total (f : Z → (U → Bool) → Bool) (u : Trials nodes h L) :=
  ∑ v : Trials nodes h L, PairScore.count f (trimmed nodes rank fit v) (trimmed nodes rank fit u)

theorem trimmed_error (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (hp : 0 < H) (hm : H ≤ Fintype.card J) (hk : 1 ≤ K)
    {z : ℕ} (hz : Fintype.card Z = 2^z) (f : Z → (U → Bool) → Bool)
    (A : Z → ℝ) (col : ∀ z, Covered (f z) K (A z))
    (u : Trials nodes h L)
    (best : ∀ v : Trials nodes h L, total nodes rank fit f u ≤ total nodes rank fit f v) :
    disagreement (liftTable f (trimmed nodes rank fit u)) (Function.uncurry f) ≤
      4 * bill (Fintype.card J) K q H h L * avg A := by
  have := kept_nonempty nodes hh room
  have menu := trimmed_menu (H:=H) nodes hh room
  have b := mean_ambiguity menu (by unfold headPrice; positivity) hp hm hk
    (first rank fit) L f A col
  let T := fun v : Trials nodes h L => liftTable f (trimmed nodes rank fit v)
  have win : ∀ v, HiddenMedoid.score T u ≤ HiddenMedoid.score T v := fun v =>
    (PairScore.score_le_iff hz f (trimmed nodes rank fit) u v).mpr (best v)
  apply (medoid T (Function.uncurry f) u win).trans
  apply (mul_le_mul_of_nonneg_left ((mono (fun v => lift_error f (trimmed nodes rank fit v))).trans b)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  unfold bill; ring

/-- Sum both sweeps over *ordered pairs*, including overlaps, equal cuts
from different histories, and the diagonal. -/
def queries (Z : Type*) [Fintype Z] (h L : ℕ) :=
  ∑ u : Trials nodes h L, ∑ v : Trials nodes h L,
    Fintype.card (PairScore.Query Z (trimmed nodes rank fit u) (trimmed nodes rank fit v))

theorem pair_evaluations (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (space : q*L + Fintype.card J ≤ Fintype.card U) {z : ℕ} (hz : Fintype.card Z = 2^z) :
    queries nodes rank fit Z h L = Fintype.card (Trials nodes h L)^2 *
      2^(z + Fintype.card U - q*L + 1) := by
  have eq (u v : Trials nodes h L) := PairScore.evaluations hz _ _
    (trimmed_size nodes rank fit hh room space u) (trimmed_size nodes rank fit hh room space v)
  simp only [queries,eq,sum_const,card_univ,smul_eq_mul,sq,mul_assoc]

theorem query_saving (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (space : q*L + Fintype.card J ≤ Fintype.card U) {z : ℕ} (hz : Fintype.card Z = 2^z)
    {m save : ℕ} (bits : Fintype.card J ≤ 2^m) (gap : 2*(m*((h+1)*L)) + save + 1 ≤ q*L) :
    queries nodes rank fit Z h L ≤ 2^(z + Fintype.card U - save) := by
  rw [pair_evaluations nodes rank fit hh room space hz]
  have c := (trimmed_count nodes hh room L).2.2.trans (Nat.pow_le_pow_left bits _)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c 2)).trans
  rw [← pow_mul,← pow_mul,← pow_add,← Nat.mul_assoc m _ 2]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem total_bound (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    {z : ℕ} (hz : Fintype.card Z = 2^z) (f : Z → (U → Bool) → Bool)
    (u : Trials nodes h L) {m : ℕ} (bits : Fintype.card J ≤ 2^m) :
    total nodes rank fit f u ≤ 2^(m*((h+1)*L)+z+Fintype.card U) := by
  have c := (trimmed_count nodes hh room L).2.2.trans (Nat.pow_le_pow_left bits _)
  apply (sum_le_sum (s:=univ) fun (v : Trials nodes h L) _ =>
    PairScore.count_le hz f (trimmed nodes rank fit v) (trimmed nodes rank fit u)).trans
  rw [sum_const,card_univ,smul_eq_mul,add_assoc,pow_add 2 (m * ((h+1)*L)),pow_mul]
  exact Nat.mul_le_mul_right _ c

/-- All histories, the minimizer, and the winning table are determined
before quantifying over any hidden covers, costs, or thresholds. -/
theorem trimmed_winner (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (space : q*L + Fintype.card J ≤ Fintype.card U) {z : ℕ} (hz : Fintype.card Z = 2^z)
    (f : Z → (U → Bool) → Bool) :
    ∃ u : Trials nodes h L, (trimmed nodes rank fit u).card = q*L ∧
      (∀ v : Trials nodes h L, total nodes rank fit f u ≤ total nodes rank fit f v) ∧
      ∀ K H : ℕ, 1 ≤ K → 0 < H → H ≤ Fintype.card J →
      ∀ A : Z → ℝ, (∀ z, Covered (f z) K (A z)) →
        disagreement (liftTable f (trimmed nodes rank fit u)) (Function.uncurry f) ≤
          4 * bill (Fintype.card J) K q H h L * avg A := by
  have := (trimmed_count nodes hh room L).1
  obtain ⟨u,_,b⟩ := exists_min_image (univ : Finset (Trials nodes h L)) (total nodes rank fit f)
    univ_nonempty
  have best := fun v => b v (mem_univ _)
  exact ⟨u,trimmed_size nodes rank fit hh room space u,best,fun _ _ hk hp hm A col =>
    trimmed_error nodes rank fit hh room hp hm hk hz f A col u best⟩

omit [DecidableEq J] [Field J] in
/-- The one-step bound can be supplied at the smaller pool size, without
replacing the original mass or the eroded term by a smaller-cube promise. -/
theorem fixed_rate {C : ℕ} {η : ℝ} (v : Valid C h η) (r : Ready C (Fintype.card J) η)
    (ql : 1 ≤ q) (cap : (q:ℝ) ≤ (Fintype.card J:ℝ)^beta η h)
    (hk : 1 ≤ K) (k : K ≤ Fintype.card J ^ C) (L : ℕ) :
    bill (Fintype.card J) K q (heads (Fintype.card J) η) h L ≤
      L * (constant C h η * (Fintype.card J:ℝ)^(-1/2+η)) :=
  mul_le_mul_of_nonneg_left (price_bound v r ql cap hk k) (by positivity)

/-- The effective integer schedule, using only an upper bound on the
log of the *mean* mass. Its growth hypotheses prevent subtraction truncation. -/
def saving (ell C v B : ℕ) : ℕ := 2^(ell/2 - B - (C+15)*v)

theorem rounded_size {s q : ℕ} (qp : 0 < q) :
    q*(s/q) ≤ s ∧ s < q*(s/q) + q := by
  have a := Nat.mod_add_div s q
  have b := Nat.mod_lt s qp
  omega

theorem schedule_gap {s m : ℕ} (qp : 0 < q) (scale : 2*q ≤ s) (large : 8 ≤ s)
    (cheap : 8*m*(h+1) ≤ q) :
    2*(m*((h+1)*(s/q))) + s/4 + 1 ≤ q*(s/q) := by
  have l := Nat.mul_le_mul_right (s/q) cheap
  rw [Nat.mul_assoc,Nat.mul_assoc] at l
  have b := (rounded_size (s:=s) qp).2
  omega

theorem schedule_mass {M ell C v B : ℕ} (qp : 0 < q)
    (fits : B+(C+15)*v ≤ ell/2)
    (one : menuPrice M K q H h (headPrice M q H h) ≤
      (2:ℝ)^((C+12)*v)/2^(ell/2)) {A : ℝ} (mass : A ≤ 2^B) :
    4 * bill M K q H h (saving ell C v B / q) * A ≤ 4 / (q*(2:ℝ)^(3*v)) := by
  let s := saving ell C v B
  have scale : (s:ℝ) * (2:ℝ)^((C+12)*v) * 2^B * 2^(3*v) = 2^(ell/2) := by
    have e : ell/2 - B - (C+15)*v + (C+12)*v + B + 3*v = ell/2 := by
      rw [Nat.add_mul] at fits
      rw [Nat.add_mul,Nat.add_mul]; omega
    unfold s saving; push_cast
    rw [← pow_add,← pow_add,← pow_add,e]
  have floor : (q:ℝ) * ((s/q:ℕ):ℝ) ≤ s := by exact_mod_cast (rounded_size (s:=s) qp).1
  have nn : 0 ≤ bill M K q H h (s/q) := by
    unfold bill menuPrice headPrice stepPrice surfaceBound; positivity
  apply (mul_le_mul_of_nonneg_left mass (mul_nonneg (by norm_num) nn)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (s/q))) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ (2:ℝ)^B)).trans
  field_simp
  have t := mul_le_mul_of_nonneg_right floor
    (by positivity : 0 ≤ (2:ℝ)^((C+12)*v)*2^B*2^(3*v))
  linarith only [t,scale]

/-- Integer comparisons sufficient for the growing-degree estimate.
`ell` is the logarithm of the original pool size and `b` rounds up
the logarithm of the step width, not of the history length. -/
structure Dyadic (M K q H h ell C v j b : ℕ) : Prop where
  pool : 2*M = 2^ell
  marks : H*2^j = M
  facets : K ≤ (2^ell)^C
  width : q ≤ 2^b
  head : b*(h+1)+(C+4)*ell ≤ j*(h+1)
  paths : (h+1)*q^(h+1) ≤ 2^(4*v)
  shift : j ≤ (C+5)*v
  tail : 8*(C*ell+ell+4*v) ≤ H
  surface : 1+C*ell ≤ (2^v)^2
  large : 3 ≤ v

variable {M ell C v j b : ℕ}

private theorem dyadic_paths (d : Dyadic M K q H h ell C v j b) (qp : 0 < q) :
    (q:ℝ)*pathCount q h ≤ (2:ℝ)^(4*v) := by
  have l : pathCount q h ≤ (h+1)*q^h := by
    have t : pathCount q h ≤ ∑ _i ∈ range (h+1), q^h :=
      sum_le_sum fun i hi => (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right qp
        (Nat.le_of_lt_succ (mem_range.mp hi)))
    simpa using t
  have u : q*pathCount q h ≤ 2^(4*v) :=
    (Nat.mul_le_mul_left _ l).trans ((show q*((h+1)*q^h) = (h+1)*q^(h+1) by ring).trans_le d.paths)
  exact_mod_cast u

private theorem pow_mon {a b : ℕ} (le : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) le

private theorem dyadic_cap (d : Dyadic M K q H h ell C v j b) : (K:ℝ) ≤ 2^(C*ell) := by
  rw [Nat.mul_comm,pow_mul]; exact_mod_cast d.facets

private theorem dyadic_head (d : Dyadic M K q H h ell C v j b) (hp : 0 < H) :
    (2:ℝ)^(ell/2) * (K * headPrice M q H h) ≤ 2 := by
  have m : (M:ℝ) = H * (2:ℝ)^j := by exact_mod_cast d.marks.symm
  have r : (H:ℝ)/M = 1/(2:ℝ)^j := by rw [m]; field_simp
  have c : (q.choose (h+1):ℝ) ≤ 2^(b*(h+1)) := by
    rw [pow_mul]
    exact_mod_cast (Nat.choose_le_pow q (h+1)).trans (Nat.pow_le_pow_left d.width _)
  have z := d.head
  rw [Nat.add_mul] at z
  have u : (2:ℝ)^(ell/2) * K * q.choose (h+1) ≤ ((2:ℝ)^j)^(h+1) := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (dyadic_cap d) (by positivity)) c
      (by positivity) (by positivity)).trans
    rw [← pow_add,← pow_add,← pow_mul]; exact pow_mon (by omega)
  rw [headPrice,r,div_pow,one_pow]
  calc
    _ = 2 * ((2:ℝ)^(ell/2)*K*q.choose (h+1) / ((2:ℝ)^j)^(h+1)) := by ring
    _ ≤ 2 := mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr u)

private theorem dyadic_tail (d : Dyadic M K q H h ell C v j b) (qp : 0 < q) :
    (2:ℝ)^(ell/2) * ((q:ℝ)*pathCount q h) * K * Real.exp (-(H:ℝ)/8) ≤ 1 := by
  let k := C*ell + ell + 4*v
  have t : (k:ℝ) ≤ H/8 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]; exact_mod_cast d.tail
  have l : (2:ℝ)^k ≤ Real.exp ((H:ℝ)/8) := by
    have u : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) u k).trans
    rw [← Real.exp_nat_mul,mul_one]; exact Real.exp_le_exp.mpr t
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
  apply le_trans _ l
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (dyadic_paths d qp) (by positivity))
    (dyadic_cap d) (by positivity) (by positivity)).trans
  rw [← pow_add,← pow_add]; exact pow_mon (by unfold k; omega)

private theorem dyadic_surface (d : Dyadic M K q H h ell C v j b) (kp : 1 ≤ K) :
    (2:ℝ)^(ell/2) * surfaceBound M K ≤ 4*M*2^v := by
  have pool : (2:ℝ)*M = 2^ell := by exact_mod_cast d.pool
  have r : ((2:ℝ)^(ell/2))^2 ≤ 2^ell := by rw [← pow_mul]; exact pow_mon (by omega)
  have log : Real.log (2*K) ≤ ((2:ℝ)^v)^2 := by
    have u : 2*(K:ℝ) ≤ 2^(1+C*ell) := by
      rw [pow_add,pow_one]; exact mul_le_mul_of_nonneg_left (dyadic_cap d) (by norm_num)
    apply (Real.log_le_log (by positivity) u).trans
    rw [Real.log_pow]
    have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) l).trans (by exact_mod_cast d.surface)
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast kp
  have t : (2:ℝ)^(ell/2) * Real.sqrt (2*M*Real.log (2*K)) ≤ (2:ℝ)^ell * 2^v := by
    rw [pool]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith))),mul_pow]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log
      (by positivity : 0 ≤ (2:ℝ)^ell)) (by positivity : 0 ≤ ((2:ℝ)^(ell/2))^2)).trans
    exact (mul_le_mul_of_nonneg_right r (by positivity)).trans_eq (by ring)
  unfold surfaceBound
  rw [← pool] at t
  linarith

/-- No constants uniform in a growing degree are imported from a fixed
degree big-O. Every charge is paid in integer powers of two. -/
theorem dyadic_price (d : Dyadic M K q H h ell C v j b) (kp : 1 ≤ K)
    (hp : 0 < H) (qp : 0 < q) :
    menuPrice M K q H h (headPrice M q H h) ≤ (2:ℝ)^((C+12)*v)/2^(ell/2) := by
  let R := (2:ℝ)^(ell/2)
  let B := surfaceBound M K
  let P := (q:ℝ)*pathCount q h
  let X := (2:ℝ)^((C+10)*v)
  have m : (M:ℝ) = H*(2:ℝ)^j := by exact_mod_cast d.marks.symm
  have mp : 0 < (M:ℝ) := by rw [m]; positivity
  have nn : 0 ≤ B := by unfold B surfaceBound; positivity
  have pn : 0 ≤ P := by unfold P; positivity
  have surf : R*B ≤ 4*M*2^v := dyadic_surface d kp
  have e : P * (2:ℝ)^v * 2^j ≤ X := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (dyadic_paths d qp)
      (by positivity)) (by positivity)).trans
    rw [← pow_add,← pow_add]
    apply pow_mon; have l := d.shift; rw [Nat.add_mul] at l ⊢; omega
  have small : P * (2:ℝ)^v ≤ X :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans e
  have a : R*P*(B/M) ≤ 4*X := by
    rw [← mul_div_assoc,div_le_iff₀ mp]
    linarith only [mul_le_mul_of_nonneg_right surf pn, mul_le_mul_of_nonneg_right small mp.le]
  have t : R*P*(4*B/H) ≤ 16*X := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [m] at surf
    linarith only [mul_le_mul_of_nonneg_right surf pn,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg H)]
  have slack : 3+20*X ≤ (2:ℝ)^((C+12)*v) := by
    rw [show (C+12)*v = (C+10)*v+2*v by ring,pow_add]
    have xl : 1 ≤ X := one_le_pow₀ (by norm_num)
    have l : (2:ℝ)^6 ≤ 2^(2*v) := pow_mon (by have := d.large; omega)
    change 3+20*X ≤ X*2^(2*v)
    nlinarith
  have tail : R*P*K*Real.exp (-(H:ℝ)/8) ≤ 1 := dyadic_tail d qp
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ slack
  have head : R*(K*headPrice M q H h) ≤ 2 := dyadic_head d hp
  calc
    _ = R*(K*headPrice M q H h) + R*P*(B/M) + R*P*(4*B/H) +
        R*P*K*Real.exp (-(H:ℝ)/8) := by unfold R P B menuPrice stepPrice; ring
    _ ≤ _ := by linarith

theorem scheduled_winner {B : ℕ} (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (hp : 0 < H) (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (qp : 0 < q)
    (fits : B+(C+15)*v ≤ ell/2)
    (space : saving ell C v B + Fintype.card J ≤ Fintype.card U)
    (bits : Fintype.card J ≤ 2^ell) (cheap : 8*ell*(h+1) ≤ q)
    (scale : 2*q ≤ saving ell C v B) (large : 8 ≤ saving ell C v B)
    (d : Dyadic (Fintype.card J) K q H h ell C v j b)
    {z : ℕ} (hz : Fintype.card Z = 2^z) (f : Z → (U → Bool) → Bool) :
    let s := saving ell C v B
    let L := s/q
    queries nodes rank fit Z h L ≤ 2^(z + Fintype.card U - s/4) ∧
    ∃ u : Trials nodes h L, (trimmed nodes rank fit u).card = q*L ∧ s < q*L+q ∧
      (∀ w : Trials nodes h L, total nodes rank fit f u ≤ total nodes rank fit f w) ∧
      ∀ A : Z → ℝ, (∀ z, Covered (f z) K (A z)) → avg A ≤ 2^B →
        disagreement (liftTable f (trimmed nodes rank fit u)) (Function.uncurry f) ≤
          4 / (q*(2:ℝ)^(3*v)) := by
  intro s L
  have round := rounded_size (s:=s) qp
  have enough : q*L + Fintype.card J ≤ Fintype.card U :=
    (Nat.add_le_add_right round.1 _).trans space
  obtain ⟨u,sz,best,win⟩ := trimmed_winner nodes rank fit hh room enough hz f
  exact ⟨query_saving nodes rank fit hh room enough hz bits (schedule_gap qp scale large cheap),
    u,sz,round.2,best,fun A col mass =>
      (win K H hk hp hm A col).trans (schedule_mass qp fits (dyadic_price d hk hp qp) mass)⟩

/-- Trying every next coefficient list at every valid prefix includes
all trials rejected by the injectivity filter. -/
def generation (h L : ℕ) :=
  ∑ r ∈ range L, Fintype.card (Trials nodes h r) * Fintype.card (Coeff J h)

theorem generation_bill (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J) (L : ℕ) :
    generation nodes h L ≤ L * Fintype.card J ^ ((h+1)*L) := by
  have b (r) (hr : r ∈ range L) :
      Fintype.card (Trials nodes h r) * Fintype.card (Coeff J h) ≤ Fintype.card J ^ ((h+1)*L) := by
    rw [trials]
    apply (Nat.mul_le_mul_right _ (trimmed_count nodes hh room r).2.2).trans
    rw [← pow_add,← Nat.mul_succ]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left _ (mem_range.mp hr))
  simpa [generation] using sum_le_sum b

/-- Winning entries are indexed by exactly the retained bits. -/
def entries (f : Z → (U → Bool) → Bool) (E : Finset U) (x : Z × PairScore.Bits Eᶜ) :=
  f x.1 (fun i => if h : i ∈ E then false else x.2 ⟨i,mem_compl.mpr h⟩)

omit [Fintype Z] in
theorem entries_lift (f : Z → (U → Bool) → Bool) (E : Finset U) (x : Z × (U → Bool)) :
    entries f E (x.1,fun i => x.2 i) = liftTable f E x := by
  apply congrArg (f x.1); funext i
  by_cases h : i ∈ E <;> simp [h]

theorem entry_count (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (space : q*L + Fintype.card J ≤ Fintype.card U) {z : ℕ} (hz : Fintype.card Z = 2^z)
    (u : Trials nodes h L) :
    Fintype.card (Z × PairScore.Bits (trimmed nodes rank fit u)ᶜ) =
      2^(z+Fintype.card U-q*L) := by
  have size := trimmed_size nodes rank fit hh room space u
  simp only [Fintype.card_prod,hz,PairScore.Bits,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,card_compl,size,← pow_add]
  congr 1; omega

#check Dyadic
#check entries_lift
#print axioms entries_lift
#check entry_count
#print axioms entry_count
#check generation_bill
#print axioms generation_bill
#check dyadic_price
#print axioms dyadic_price
#check scheduled_winner
#print axioms scheduled_winner
#check schedule_mass
#print axioms schedule_mass
#check trimmed_winner
#print axioms trimmed_winner
#check pair_evaluations
#print axioms pair_evaluations
#check query_saving
#print axioms query_saving
#check total_bound
#print axioms total_bound
#check fixed_rate
#print axioms fixed_rate
#check trimmed_count
#print axioms trimmed_count
#check trimmed_size
#print axioms trimmed_size
#check trimmed_error
#print axioms trimmed_error
end Trimmed

#check run_bound
#print axioms run_bound
#check mean_ambiguity
#print axioms mean_ambiguity
#check history_medoid
#print axioms history_medoid
#check iterated_erosion
#print axioms iterated_erosion
#check cut_size
#print axioms cut_size
#check first_fresh
#print axioms first_fresh
#check pool_increment
#print axioms pool_increment
end LeakyCovers.IteratedErosion
