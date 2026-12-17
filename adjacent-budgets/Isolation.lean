module
public import Machine

@[expose] public section
namespace Adjacent.Hash
open Finset Filter Layout Protocol Product Adjacent.Uniform
open scoped Classical
noncomputable section

variable {s i : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def project (h : i ≤ height s) (A : Matrix s) (x : Word s) : Word i :=
  fun j => hashBit (A (j.castLE h)) x

theorem bit_unique {x y u v : Word s} {k : Fin s} (diff : x k ≠ y k)
    (same : ∀ l, l ≠ k → u l = v l)
    (hu : hashBit u x = hashBit u y) (hv : hashBit v x = hashBit v y) : u k = v k := by
  let rest := fun z : Word s => ∑ l ∈ univ.erase k, (u l && z l).toNat
  have eq (w z : Word s) (h : ∀ l, l ≠ k → u l = w l) :
      hashBit w z = decide (((w k && z k).toNat + rest z) % 2 = 1) := by
    have e : rest z = ∑ l ∈ univ.erase k, (w l && z l).toNat := by
      apply sum_congr rfl
      intro l hl; rw [h l (mem_erase.mp hl).1]
    rw [e,add_sum_erase _ (fun l => (w l && z l).toNat) (mem_univ k)]; rfl
  rw [eq u x (fun _ _ => rfl),eq u y (fun _ _ => rfl),Bool.eq_iff_iff,
    decide_eq_true_iff,decide_eq_true_iff] at hu
  rw [eq v x same,eq v y same,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff] at hv
  cases hx : x k <;> cases hy : y k <;> simp [hx,hy] at diff
  all_goals
    cases ha : u k <;> cases hb : v k <;> simp [hx,hy,ha,hb] at hu hv ⊢ <;> omega

theorem overwrite_bound (P : X → Prop) (f : X → Word i → X)
    (inj : ∀ A B, P A → P B → ∀ u v, f A u = f B v → A = B ∧ u = v) :
    count P * 2^i ≤ Fintype.card X := by
  let C := univ.filter P
  let F := fun z : ↥C × Word i => f z.1.val z.2
  have hf : Function.Injective F := by
    intro a b e
    obtain ⟨e₁,e₂⟩ := inj _ _ (mem_filter.mp a.1.property).2 (mem_filter.mp b.1.property).2 _ _ e
    exact Prod.ext (Subtype.ext e₁) e₂
  have H := Fintype.card_le_of_injective F hf
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at H
  exact H

/-- Overwrite the column distinguishing the two inputs in the first i rows.
Each collision can be recovered uniquely from the other columns. -/
theorem collision (h : i ≤ height s) {x y : Word s} (hne : x ≠ y) :
    count (fun A : Matrix s => project h A x = project h A y) * 2^i ≤ Fintype.card (Matrix s) := by
  obtain ⟨k,hk⟩ : ∃ j, x j ≠ y j := not_forall.mp (fun h => hne (funext h))
  let f : Matrix s → Word i → Matrix s := fun D z j l =>
    if a : j.val < i then if l = k then z ⟨j.val,a⟩ else D j l else D j l
  apply overwrite_bound _ f
  intro A B hx hy u v eq
  constructor
  · funext j l
    have other : ∀ r, r ≠ k → A j r = B j r := by
      intro r hr
      have e := congrFun (congrFun eq j) r
      by_cases h' : j.val < i <;> simpa [f,h',hr] using e
    by_cases a : j.val < i
    · by_cases hl : l = k
      · subst l
        have he (D : Matrix s) (z : Word s) : project h D z ⟨j.val,a⟩ = hashBit (D j) z := rfl
        exact bit_unique hk other
          ((he A x).symm.trans ((congrFun hx ⟨j.val,a⟩).trans (he A y)))
          ((he B x).symm.trans ((congrFun hy ⟨j.val,a⟩).trans (he B y)))
      exact other _ hl
    simpa [f,a] using congrFun (congrFun eq j) l
  · funext j
    simpa [f] using congrFun (congrFun eq (j.castLE h)) k

abbrev Pair (s : ℕ) := Matrix s × Matrix s
abbrev Trial (s i : ℕ) := Pair s × Word i

theorem sum_count (P : X → Prop) :
    count P = ∑ x, if P x then 1 else (0 : ℕ) := by
  rw [sum_boole,Nat.cast_id]; rfl

theorem on_graph (f : X → Y) (P : X → Prop) :
    count (fun z : X × Y => f z.1 = z.2 ∧ P z.1) = count P := by
  rw [count_pair,sum_count P]
  apply sum_congr rfl
  intro x _
  rw [sum_count,sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem on_first (P : X → Prop) (Y : Type) [Fintype Y] :
    count (fun z : X × Y => P z.1) = count P * Fintype.card Y := by
  rw [count_pair,sum_count P,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [count,h]

theorem on_second (X : Type) [Fintype X] (P : Y → Prop) :
    count (fun z : X × Y => P z.2) = Fintype.card X * count P := by
  rw [count_pair,sum_const_nat (m := count P) (fun _ _ => rfl),card_univ]

def survives (h : i ≤ height s) (x : Word s) (t : Trial s i) := project h t.1.1 x = t.2

theorem marginal (h : i ≤ height s) (x : Word s) :
    count (survives h x) = Fintype.card (Pair s) := by
  have eq := on_graph (fun p : Pair s => project h p.1 x) (fun _ => True)
  have e : (fun t : Trial s i => project h t.1.1 x = t.2 ∧ True) = survives h x := by
    funext t; exact propext (and_iff_left trivial)
  rw [e] at eq
  exact eq.trans (by simp [count])

theorem joint (h : i ≤ height s) {x y : Word s} (hne : x ≠ y) :
    count (fun t => survives h x t ∧ survives h y t) * 2^i ≤ Fintype.card (Pair s) := by
  let P := fun A : Matrix s => project h A x = project h A y
  have bound := on_graph (fun p : Pair s => project h p.1 x) (fun p => P p.1)
  rw [on_first P] at bound
  apply le_trans (Nat.mul_le_mul_right _ (count_le (P := fun t => survives h x t ∧ survives h y t)
    (fun _ u => And.intro u.1 (Eq.trans u.1 u.2.symm)) |>.trans bound.le))
  rw [Nat.mul_right_comm,Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (collision h hne)

def hits (h : i ≤ height s) (D : Finset (Word s)) (t : Trial s i) :=
  ∑ x ∈ D, if survives h x t then 1 else (0 : ℕ)

theorem hit_moments (h : i ≤ height s) (D : Finset (Word s)) (hd : D.card = 2^i) :
    (∑ t, hits h D t) = Fintype.card (Trial s i) ∧
    (∑ t, hits h D t * hits h D t) ≤ 2 * Fintype.card (Trial s i) := by
  have card : Fintype.card (Trial s i) = 2^i*Fintype.card (Pair s) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm]
  have one (x : Word s) : (∑ t, if survives h x t then 1 else (0 : ℕ)) = Fintype.card (Pair s) := by
    rw [sum_boole,Nat.cast_id]; exact marginal h x
  constructor
  · unfold hits
    rw [sum_comm,card,← hd]
    exact sum_const_nat (fun x _ => one x)
  let J := fun x y : Word s => ∑ t : Trial s i,
    (if survives h x t then 1 else (0 : ℕ)) * (if survives h y t then 1 else (0 : ℕ))
  have row : ∀ x ∈ D, ∑ y ∈ D, J x y ≤ 2*Fintype.card (Pair s) := by
    intro x hx
    have diag : J x x = Fintype.card (Pair s) := by
      rw [← one x]
      apply sum_congr rfl
      intro t _; split <;> simp
    have off : ∀ y ∈ D.erase x, J x y * 2^i ≤ Fintype.card (Pair s) := by
      intro y hy
      have eq : J x y = count (fun t => survives h x t ∧ survives h y t) := by
        rw [sum_count]
        apply sum_congr rfl
        intro t _
        by_cases a : survives h x t <;> by_cases b : survives h y t <;> simp [a,b]
      rw [eq]; exact joint h (mem_erase.mp hy).1.symm
    have u := sum_le_sum off
    rw [← sum_mul,sum_const_nat (m := Fintype.card (Pair s)) (fun _ _ => rfl)] at u
    have c : (D.erase x).card ≤ 2^i := (card_le_card (erase_subset ..)).trans hd.le
    have v := u.trans (Nat.mul_le_mul_right _ c)
    rw [Nat.mul_comm (2^i)] at v
    have := Nat.le_of_mul_le_mul_right v (by positivity)
    rw [← add_sum_erase _ _ hx,diag]
    omega
  have eq : (∑ t, hits h D t * hits h D t) = ∑ x ∈ D, ∑ y ∈ D, J x y := by
    unfold hits
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_comm
  rw [eq,card]
  exact (sum_le_sum row).trans (by
    rw [sum_const_nat (m := 2*Fintype.card (Pair s)) (fun _ _ => rfl),hd]; exact le_of_eq (by ring))

def passes (h : i ≤ height s) (f : Word s → Word s) (y x : Word s) (t : Trial s i) :=
  survives h x t ∧ project (Nat.sub_le (height s) i) t.1.2 (f x) =
    project (Nat.sub_le (height s) i) t.1.2 y

def isolated (h : i ≤ height s) (f : Word s → Word s) (y : Word s) (t : Trial s i) :=
  (∃ x, passes h f y x t) ∧ ∀ x, passes h f y x t → f x = y

theorem outside (h : i ≤ height s) (f : Word s → Word s) (y : Word s) :
    8*count (fun t => ∃ x, f x ≠ y ∧ passes h f y x t) ≤ Fintype.card (Trial s i) := by
  let Q := fun x t => f x ≠ y ∧ passes h f y x t
  have one : ∀ x, count (Q x)*2^height s ≤ Fintype.card (Trial s i) := by
    intro x
    by_cases hx : f x = y
    · simp [Q,hx,count]
    let P := fun B : Matrix s =>
      project (Nat.sub_le (height s) i) B (f x) = project (Nat.sub_le (height s) i) B y
    have eq : count (Q x) ≤ Fintype.card (Matrix s) * count P := by
      have e := on_graph (fun p : Pair s => project h p.1 x) (fun p => P p.2)
      rw [on_second] at e
      exact (count_le fun _ hz => hz.2).trans e.le
    apply (Nat.mul_le_mul_right _ eq).trans
    have col : count P * 2^(height s-i) ≤ Fintype.card (Matrix s) :=
      collision (Nat.sub_le _ _) hx
    calc
      _ = Fintype.card (Matrix s) * (count P*2^(height s-i)) * 2^i := by
        rw [Nat.mul_assoc,Nat.mul_assoc _ _ (2^i),Nat.mul_assoc (count P),← pow_add,Nat.sub_add_cancel h]
      _ ≤ Fintype.card (Matrix s) * Fintype.card (Matrix s) * 2^i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ col)
      _ = _ := by
        rw [Fintype.card_prod,Fintype.card_prod,show Fintype.card (Word i) = 2^i by simp [Word]]
  have small : 8*(2:ℕ)^s ≤ 2^height s := by
    unfold height
    rw [pow_add,Nat.mul_comm]
    apply Nat.mul_le_mul_left
    exact le_trans (by omega) (Nat.le_pow_clog (by decide : 1 < 2) (64*(s+2)))
  have loss := cover_count (fun t => ∃ x, Q x t) Q (fun _ ht => ht) _ one
  have e : Fintype.card (Word s) = 2^s := by simp [Word]
  rw [e] at loss
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^s)
  refine le_trans ?_ loss
  rw [← Nat.mul_assoc,Nat.mul_comm (2^s),Nat.mul_comm _ (2^height s)]
  exact Nat.mul_le_mul_right _ small

omit [Fintype X] in
theorem take_count (A : Finset X) {k : ℕ} (h : k ≤ A.card) : ∃ B ⊆ A, B.card = k := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ k ih =>
    obtain ⟨B,hb,hc⟩ := ih (by omega)
    have ne : ¬A ⊆ B := fun sub => by have := card_le_card sub; omega
    obtain ⟨x,hx,hn⟩ := not_subset.mp ne
    exact ⟨insert x B,insert_subset hx hb,by rw [card_insert_of_notMem hn,hc]⟩

theorem retain (P : X → Prop) {k : ℕ} (h : k ≤ count P) :
    ∃ D : Finset X, (∀ x ∈ D, P x) ∧ D.card = k := by
  obtain ⟨D,hd,hc⟩ := take_count _ h
  exact ⟨D,fun _ hx => (mem_filter.mp (hd hx)).2,hc⟩

theorem isolate_event (Z : X → ℕ) (P Q : X → Prop)
    (first : ∑ t, Z t = Fintype.card X)
    (second : ∑ t, Z t * Z t ≤ 2 * Fintype.card X)
    (other : 8*count P ≤ Fintype.card X)
    (ok : ∀ t, 0 < Z t → ¬P t → Q t) : 3*Fintype.card X ≤ 8*count Q := by
  apply le_trans (isolate Z (univ.filter P) first second other)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨win,notbad⟩ := mem_sdiff.mp ht
  exact mem_filter.mpr ⟨mem_univ _,ok _ (mem_filter.mp win).2
    (fun h => notbad (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem output_isolation (h : i ≤ height s) (f : Word s → Word s) (y : Word s)
    (hf : 2^i ≤ count (fun x => f x = y)) :
    3*Fintype.card (Trial s i) ≤ 8*count (isolated h f y) := by
  obtain ⟨D,hd,hs⟩ := retain _ hf
  obtain ⟨first,second⟩ := hit_moments h D hs
  apply isolate_event (hits h D) _ _ first second (outside h f y)
  intro t hw notbad
  have hit : ∃ x ∈ D, survives h x t := by
    by_contra! no
    have zero : hits h D t = 0 := sum_eq_zero (fun x hx => ite_eq_right (no x hx))
    omega
  obtain ⟨x,hx,pos⟩ := hit
  exact ⟨⟨x,pos,by rw [hd x hx]⟩,fun u hu => Classical.byContradiction fun ne => notbad ⟨u,ne,hu⟩⟩

#print axioms output_isolation
#print axioms hit_moments
#print axioms collision
end
end Adjacent.Hash
