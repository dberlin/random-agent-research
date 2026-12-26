module
public import CubeDegree
@[expose] public section
namespace PartialComposition.FractionalPacking
open Finset
open scoped Classical
noncomputable section

variable {I Ω : Type}

/-- Both endpoints must be legal, with distinct labels. -/
def Opposite (f : Promise Ω) (x z : Ω) : Prop :=
  ∃ b c, f x = some b ∧ f z = some c ∧ c ≠ b

def flag (P : Prop) : ℝ := if P then 1 else 0

private theorem flag_nn (P : Prop) : 0 ≤ flag P := by
  unfold flag; split <;> simp

section Packing
variable [Fintype Ω] {B : Bits I Ω} {f : Promise Ω} {x : Ω} {a : I → ℝ} {p : Ω → ℝ}

def load (B : Bits I Ω) (x : Ω) (p : Ω → ℝ) (i : I) : ℝ :=
  ∑ z, p z * flag (B.encode z i ≠ B.encode x i)

/-- Extend the masses by zero outside the legal opposite inputs. -/
def Feasible (B : Bits I Ω) (f : Promise Ω) (x : Ω) (a : I → ℝ) (p : Ω → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧ (∀ z, ¬ Opposite f x z → p z = 0) ∧ ∀ i, load B x p i ≤ a i

def totals (B : Bits I Ω) (f : Promise Ω) (x : Ω) (a : I → ℝ) : Set ℝ :=
  {r | ∃ p, Feasible B f x a p ∧ ∑ z, p z = r}

/-- The value `B(f,x;a)`; `maximum` proves attainment, including for empty support. -/
def cost (B : Bits I Ω) (f : Promise Ω) (x : Ω) (a : I → ℝ) : ℝ :=
  sSup (totals B f x a)

theorem Feasible.opposite (h : Feasible B f x a p) {z : Ω} (hz : p z ≠ 0) :
    Opposite f x z := by
  by_contra no
  exact hz (h.2.1 z no)

theorem Feasible.mass_le (h : Feasible B f x a p) (z : Ω) (i : I)
    (hi : B.encode z i ≠ B.encode x i) : p z ≤ a i := by
  have le : p z * flag (B.encode z i ≠ B.encode x i) ≤ load B x p i :=
    single_le_sum (fun y _ => mul_nonneg (h.1 y) (flag_nn (B.encode y i ≠ B.encode x i)))
      (mem_univ z)
  simpa [flag, hi] using le.trans (h.2.2 i)

theorem maximum [Fintype I] (B : Bits I Ω) (f : Promise Ω) (x : Ω) (ha : ∀ i, 0 ≤ a i) :
    IsGreatest (totals B f x a) (cost B f x a) := by
  let S := {p | Feasible B f x a p}
  have closed : IsClosed S := by
    simp only [S, Feasible, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
      ((isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply z) continuous_const).inter ?_)
    exact isClosed_iInter fun i => isClosed_le (continuous_finsetSum univ fun z _ =>
      (continuous_apply z).mul continuous_const) continuous_const
  have box : IsCompact (Set.univ.pi fun _ : Ω => Set.Icc (0 : ℝ) (∑ i, a i)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have compact : IsCompact S := by
    refine box.of_isClosed_subset closed ?_
    intro p hp z _
    change Feasible B f x a p at hp
    refine ⟨hp.1 z, ?_⟩
    by_cases hz : p z = 0
    · rw [hz]; exact sum_nonneg fun i _ => ha i
    obtain ⟨b,c,hx,hz',ne⟩ := hp.opposite hz
    have diff : z ≠ x := fun e => ne (Option.some.inj (hz'.symm.trans ((congrArg f e).trans hx)))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (B.inj.ne diff)
    exact (hp.mass_le z i hi).trans (single_le_sum (fun j _ => ha j) (mem_univ i))
  have ne : S.Nonempty := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl,
    fun i => by simpa [load] using ha i⟩
  obtain ⟨p,hp,top⟩ := compact.exists_isMaxOn ne
    (f := fun p => ∑ z, p z) (continuous_finsetSum univ fun z _ => continuous_apply z).continuousOn
  have best : IsGreatest (totals B f x a) (∑ z, p z) := by
    refine ⟨⟨p,hp,rfl⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact top hq
  rw [cost, best.csSup_eq]
  exact best

end Packing

section Push
variable {Y : Type} [Fintype Ω]

private def push (F : Ω → Y) (p : Ω → ℝ) (y : Y) :=
  ∑ z, if F z = y then p z else 0

private theorem push_nn (F : Ω → Y) {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z) (y : Y) :
    0 ≤ push F p y := by
  exact sum_nonneg fun z _ => by split <;> [exact hp z; exact le_rfl]

private theorem push_ne {F : Ω → Y} {p : Ω → ℝ} {y : Y} (h : push F p y ≠ 0) :
    ∃ z, p z ≠ 0 ∧ F z = y := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hz
  · exact ⟨z,hz,by assumption⟩
  · exact False.elim (hz rfl)

private theorem push_sum [Fintype Y] (F : Ω → Y) (p : Ω → ℝ) (t : Y → ℝ) :
    ∑ y, push F p y * t y = ∑ z, p z * t (F z) := by
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

end Push

section Composition
variable {J : I → Type} {f : Promise (Cube I)} {g : ∀ i, Promise (Cube (J i))}
  {u : Blocks J} {x : Cube I} {a : Sigma J → ℝ}

private theorem eval_complete [Fintype I] (f : Promise (Cube I)) (hu : complete g u x) :
    composition f g u = f x := by
  have h : ∃ y, complete g u y := ⟨x,hu⟩
  rw [composition, dite_eq_left h]
  exact congrArg f (funext fun i => Option.some.inj ((h.choose_spec i).symm.trans (hu i)))

variable [Fintype I] [∀ i, Fintype (J i)]

def innerCosts (g : ∀ i, Promise (Cube (J i))) (u : Blocks J) (a : Sigma J → ℝ) (i : I) :=
  cost (ordinary (J i)) (g i) (u i) (fun j => a ⟨i,j⟩)

/-- Push the packing to output strings. Its changed-output marginal in each
block is itself an inner packing for that block's physical capacities. -/
theorem project (hu : complete g u x) (ha : ∀ s, 0 ≤ a s) :
    totals (blocks J) (composition f g) u a ⊆ totals (ordinary I) f x (innerCosts g u a) := by
  rintro _ ⟨p,hp,rfl⟩
  let Y (v : Blocks J) (i : I) := (g i (v i)).getD false
  have legal (v : Blocks J) (hv : p v ≠ 0) : complete g v (Y v) ∧ Opposite f x (Y v) := by
    obtain ⟨b,c,hb,hc,ne⟩ := hp.opposite hv
    rw [eval_complete f hu] at hb
    have ok : complete g v (Y v) := by
      unfold composition at hc
      split at hc
      · rename_i h
        intro i
        simp [Y, h.choose_spec i]
      · contradiction
    rw [eval_complete f ok] at hc
    exact ⟨ok,b,c,hb,hc,ne⟩
  refine ⟨push Y p, ⟨push_nn Y hp.1, ?_, ?_⟩, by simpa using push_sum Y p (fun _ => 1)⟩
  · intro y hy
    by_contra h
    obtain ⟨v,hv,rfl⟩ := push_ne h
    exact hy (legal v hv).2
  intro i
  let r (v : Blocks J) := p v * flag (Y v i ≠ x i)
  let proj (v : Blocks J) := v i
  have hr (v) : 0 ≤ r v := mul_nonneg (hp.1 v) (flag_nn _)
  apply (maximum (ordinary (J i)) (g i) (u i) (fun j => ha ⟨i,j⟩)).2
  refine ⟨push proj r, ⟨push_nn proj hr, ?_, ?_⟩, ?_⟩
  · intro z hz
    by_contra h
    obtain ⟨v,hv,rfl⟩ := push_ne h
    have hv' := (mul_ne_zero_iff.mp hv).1
    have diff : Y v i ≠ x i := by
      intro e
      simp [r,flag,e] at hv
    exact hz ⟨_,_,hu i,(legal v hv').1 i,diff⟩
  · intro j
    rw [load, push_sum]
    apply le_trans _ (hp.2.2 ⟨i,j⟩)
    apply sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_right _ (flag_nn _)
    unfold r flag
    split <;> simp [hp.1 v]
  · rw [load, push_sum]
    simpa [r,ordinary] using push_sum proj r (fun _ => 1)

end Composition

/-- A product of normalized block laws has each specified block marginal. -/
private theorem product_marginal [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (K : ∀ i, X i → ℝ) (one : ∀ i, ∑ z, K i z = 1) (i : I) (t : X i → ℝ) :
    ∑ v : ∀ i, X i, (∏ k, K k (v k)) * t (v i) = ∑ z, K i z * t z := by
  let L := Function.update K i (fun z => K i z * t z)
  have eq (v : ∀ i, X i) : (∏ k, K k (v k)) * t (v i) = ∏ k, L k (v k) := by
    rw [← prod_erase_mul univ _ (mem_univ i), ← prod_erase_mul univ (fun k => L k (v k))
      (mem_univ i), mul_assoc]
    congr 1
    · exact prod_congr rfl fun k hk => by rw [show L k = K k from
        Function.update_of_ne (mem_erase.mp hk).1 _ _]
    · simp [L]
  simp only [eq]
  rw [← Fintype.prod_sum L, ← prod_erase_mul univ _ (mem_univ i)]
  have rest : (∏ k ∈ univ.erase i, ∑ z, L k z) = 1 := by
    apply prod_eq_one
    intro k hk
    rw [show L k = K k from Function.update_of_ne (mem_erase.mp hk).1 _ _]
    exact one k
  simp [rest, L]

/-- Use the normalized maximizer on a change and a point mass otherwise.
At zero cost the point mass suffices: a positive outer mass cannot change this bit. -/
private theorem block_law [Fintype I] {g : Promise (Cube I)} {u : Cube I} {x : Bool}
    (hu : g u = some x) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let b := cost (ordinary I) g u a
    ∃ K : Bool → Cube I → ℝ, (∀ y z, 0 ≤ K y z) ∧ (∀ y, ∑ z, K y z = 1) ∧
      (∀ y z, (y ≠ x → 0 < b) → K y z ≠ 0 → g z = some y) ∧
      ∀ y i, load (ordinary I) u (K y) i ≤ flag (y ≠ x) * (a i / b) := by
  intro b
  obtain ⟨p,hp,total⟩ := (maximum (ordinary I) g u ha).1
  change ∑ z, p z = b at total
  have nn : 0 ≤ b := total ▸ sum_nonneg fun z _ => hp.1 z
  let K (y : Bool) (z : Cube I) :=
    if y ≠ x ∧ 0 < b then p z / b else if u = z then (1 : ℝ) else 0
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro y z
    unfold K
    split
    · exact div_nonneg (hp.1 z) nn
    · split <;> simp
  · intro y
    by_cases h : y ≠ x ∧ 0 < b
    · simp only [K, ite_eq_left h, div_eq_mul_inv, ← sum_mul, total, mul_inv_cancel₀ h.2.ne']
    · simp [K,h]
  · intro y z live hz
    by_cases ne : y ≠ x
    · have nz : p z ≠ 0 := by
        intro zero
        simp [K,ne,live ne,zero] at hz
      obtain ⟨d,c,hd,hc,diff⟩ := hp.opposite nz
      have dx := Option.some.inj (hd.symm.trans hu)
      have cy : c = y := by
        subst d
        cases x <;> cases y <;> cases c <;> first | rfl | contradiction
      exact hc.trans (congrArg some cy)
    · have e : u = z := by
        by_contra h
        simp [K,ne,h] at hz
      rw [← e,hu,not_ne_iff.mp ne]
  · intro y i
    by_cases h : y ≠ x ∧ 0 < b
    · simp only [load, K, ite_eq_left h, div_mul_eq_mul_div, flag, ite_eq_left h.1, one_mul]
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (hp.2.2 i) (inv_nonneg.mpr nn)
    · have zero : load (ordinary I) u (K y) i = 0 := by
        apply sum_eq_zero
        intro z _
        by_cases e : u = z <;> simp [K,h,e,flag]
      rw [zero]
      exact mul_nonneg (flag_nn _) (div_nonneg (ha i) nn)

section Composition
variable [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
  {f : Promise (Cube I)} {g : ∀ i, Promise (Cube (J i))}
  {u : Blocks J} {x : Cube I} {a : Sigma J → ℝ}

/-- Lift every feasible outer mass by mixing independent block laws, without
changing its total or exceeding any physical coordinate capacity. -/
theorem lift (hu : complete g u x) (ha : ∀ s, 0 ≤ a s) :
    totals (ordinary I) f x (innerCosts g u a) ⊆ totals (blocks J) (composition f g) u a := by
  rintro _ ⟨p,hp,rfl⟩
  choose K nn one legal bound using fun i => block_law (hu i) (fun j => ha ⟨i,j⟩)
  let law (y : Cube I) (v : Blocks J) := ∏ i, K i (y i) (v i)
  let q (v : Blocks J) := ∑ y, p y * law y v
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    exact sum_nonneg fun y _ => mul_nonneg (hp.1 y) (prod_nonneg fun i _ => nn i _ _)
  · intro v hv
    by_contra h
    obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨py,ly⟩ := mul_ne_zero_iff.mp hy
    have comp : complete g v y := by
      intro i
      apply legal i (y i) (v i) _ (prod_ne_zero_iff.mp ly i (mem_univ i))
      intro diff
      exact (lt_of_le_of_ne (hp.1 y) (Ne.symm py)).trans_le (hp.mass_le y i diff)
    apply hv
    rw [Opposite, eval_complete f hu, eval_complete f comp]
    exact hp.opposite py
  · rintro ⟨i,j⟩
    let b := innerCosts g u a i
    let t (z : Cube (J i)) := flag (z j ≠ u i j)
    have marg (y : Cube I) : ∑ v, law y v * t (v i) = load (ordinary (J i)) (u i) (K i (y i)) j :=
      product_marginal (fun k => K k (y k)) (fun k => one k (y k)) i t
    change ∑ v, q v * t (v i) ≤ a ⟨i,j⟩
    simp only [q, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, marg]
    have bn : 0 ≤ b := le_trans (sum_nonneg fun y _ => mul_nonneg (hp.1 y) (flag_nn _)) (hp.2.2 i)
    calc
      _ ≤ ∑ y, p y * (flag (y i ≠ x i) * (a ⟨i,j⟩ / b)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (bound i (y i) j) (hp.1 y)
      _ = load (ordinary I) x p i * (a ⟨i,j⟩ / b) := by
        simp only [load, ordinary, id_eq, sum_mul, mul_assoc]
      _ ≤ b * (a ⟨i,j⟩ / b) := mul_le_mul_of_nonneg_right (hp.2.2 i) (div_nonneg (ha _) bn)
      _ ≤ a ⟨i,j⟩ := by
        rcases bn.eq_or_lt with h | h
        · rw [← h,zero_mul]; exact ha _
        · rw [mul_div_cancel₀ _ h.ne']
  · have total (y : Cube I) : ∑ v, law y v = 1 := by
      unfold law
      rw [← Fintype.prod_sum (fun i => K i (y i))]
      exact prod_eq_one fun i _ => one i _
    unfold q
    rw [sum_comm]
    simp only [← mul_sum, total, mul_one]

/-- Exact composition on arbitrary promises, for all nonnegative capacities. -/
theorem composition_cost (f : Promise (Cube I)) (hu : complete g u x) (ha : ∀ s, 0 ≤ a s) :
    cost (blocks J) (composition f g) u a = cost (ordinary I) f x (innerCosts g u a) :=
  congrArg sSup (Set.Subset.antisymm (project hu ha) (lift hu ha))

#check maximum
#check project
#check lift
#check composition_cost
#print axioms maximum
#print axioms project
#print axioms lift
#print axioms composition_cost
end Composition
end
end PartialComposition.FractionalPacking
