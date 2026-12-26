module

public import CylinderSelection

@[expose] public section
noncomputable section
namespace LeakyCovers.CylinderRank
open Finset CylinderMixing CylinderSelection
open scoped Classical

/-! Deterministic row construction on an indexed multiset of cuts. The
conditional count is the number of solutions for the old-row coefficients
matching the pinned prefix, times the number of unconstrained outside bits. -/

variable {I Ω : Type*} [Fintype I] [DecidableEq I] {t q s : ℕ}

abbrev MatrixAt (I : Type*) (t : ℕ) := Word I →+ Word (Fin t)

def dot (r : Word I) : Word I →+ ZMod 2 where
  toFun x := ∑ i, r i * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

def append (M : MatrixAt I t) (r : Word I) : MatrixAt I (t+1) where
  toFun x := Fin.cons (α := fun _ => ZMod 2) (dot r x) (M x)
  map_zero' := by funext i; cases i using Fin.cases <;> simp
  map_add' x y := by funext i; cases i using Fin.cases <;> simp

private theorem binary (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) a

private theorem unit_dot (r : Word I) (j : I) : dot r (Pi.single j 1) = r j := by
  change (∑ i, r i * (Pi.single j 1 : Word I) i) = _
  rw [sum_eq_single j]
  · simp
  · intro i _ h; simp [Pi.single_eq_of_ne h]
  · simp

private theorem represent (f : Word I →+ ZMod 2) (x : Word I) :
    f x = dot (fun i => f (Pi.single i 1)) x := by
  have e : x = ∑ i, if x i = 0 then (0 : Word I) else Pi.single i 1 := by
    funext j
    rw [Finset.sum_apply (M := fun _ : I => ZMod 2),sum_eq_single j]
    · rcases binary (x j) with h|h <;> simp [h]
    · intro i _ h; split <;> simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  conv => lhs; rw [e,map_sum]
  apply sum_congr rfl; intro i _
  rcases binary (x i) with h|h <;> simp [h]

/-- A combination of old rows evaluated on the i-th coordinate vector. -/
def entry (M : MatrixAt I t) (a : Word (Fin t)) (i : I) := dot a (M (Pi.single i 1))

private theorem same_on (M : MatrixAt I t) (D : Finset I) (r : Word I) (a : Word (Fin t))
    (agree : ∀ i ∈ D, r i = entry M a i) (x : Word I) (hx : ∀ i ∉ D, x i = 0) :
    dot r x = dot a (M x) := by
  change dot r x = (dot a |>.comp M) x
  rw [represent ((dot a).comp M)]
  apply sum_congr rfl; intro i _
  by_cases h : i ∈ D
  · rw [agree i h]; rfl
  · simp [hx i h]

variable {M : MatrixAt I t} {D : Finset I}

omit [DecidableEq I] in
private theorem upgrade (ok : Survives M D) (r : Word I) (v : Word I)
    (hv : ∀ i ∉ D, v i = 0) (z : M v = 0) (one : dot r v = 1) :
    Survives (append M r) D := by
  intro y
  obtain ⟨x,hx,mx⟩ := ok (fun i => y i.succ)
  rcases binary (y 0 - dot r x) with h|h
  · refine ⟨x,hx,?_⟩
    funext i; cases i using Fin.cases with
    | zero => exact (sub_eq_zero.mp h).symm
    | succ i => exact congrFun mx i
  · refine ⟨x+v,fun i hi => by simp [hx i hi,hv i hi],?_⟩
    funext i; cases i using Fin.cases with
    | zero =>
      change dot r (x+v) = y 0
      rw [map_add,one,add_comm,← h,sub_add_cancel]
    | succ i =>
      change M (x+v) i = _
      rw [map_add,z,add_zero]; exact congrFun mx i

/-- Failed rows are precisely the restricted span. No rank test on the
whole coordinate set substitutes for the one on D. -/
theorem failure_iff (ok : Survives M D) (r : Word I) :
    ¬ Survives (append M r) D ↔ ∃ a, ∀ i ∈ D, r i = entry M a i := by
  constructor
  · intro fail
    have descent (x y : Word I) (hx : ∀ i ∉ D, x i = 0) (hy : ∀ i ∉ D, y i = 0)
        (eq : M x = M y) : dot r x = dot r y := by
      have t : dot r (x-y) = 0 := (binary _).resolve_right fun h =>
        fail (upgrade ok r (x-y) (fun i hi => by simp [hx i hi,hy i hi]) (by simp [eq]) h)
      rwa [map_sub,sub_eq_zero] at t
    choose v hv mv using ok
    let f : Word (Fin t) →+ ZMod 2 :=
      { toFun := fun y => dot r (v y)
        map_zero' := (descent _ 0 (hv 0) (by simp) (by simp [mv])).trans (map_zero _)
        map_add' := fun a b => (descent _ (v a + v b) (hv _) (fun i hi => by
          simp [hv a i hi,hv b i hi]) (by simp [mv])).trans (map_add _ _ _) }
    refine ⟨fun j => f (Pi.single j 1),fun i hi => ?_⟩
    rw [entry,← represent,← unit_dot r i]
    exact descent _ _ (fun j hj => Pi.single_eq_of_ne (show j ≠ i by grind) _)
      (hv _) (mv _).symm
  · rintro ⟨a,agree⟩ new
    obtain ⟨x,hx,h⟩ := new (Pi.single 0 1)
    have hn : dot r x = 1 := by simpa [append] using congrFun h 0
    have hz : M x = 0 := by
      funext i; simpa [append] using congrFun h i.succ
    have eq := same_on M D r a agree x hx
    simp [hz,hn] at eq

private theorem unique_coeff (ok : Survives M D) (r : Word I) {a b : Word (Fin t)}
    (ha : ∀ i ∈ D, r i = entry M a i) (hb : ∀ i ∈ D, r i = entry M b i) : a = b := by
  funext j
  obtain ⟨x,hx,h⟩ := ok (Pi.single j 1)
  have e := (same_on M D r a ha x hx).symm.trans (same_on M D r b hb x hx)
  rwa [h,unit_dot,unit_dot] at e

/-- All old-row combinations matching the pinned coordinates on this cut.
The constraints are binary linear equations in t coefficients. -/
def solutions (M : MatrixAt I t) (D free : Finset I) (r : Word I) :=
  univ.filter fun a => ∀ i ∈ D, i ∉ free → r i = entry M a i

/-- Integer numerator with denominator 2^|free|. Bits outside D are unconstrained. -/
def mass (M : MatrixAt I t) (D free : Finset I) (r : Word I) : ℕ :=
  (solutions M D free r).card * 2 ^ (free \ D).card

private theorem mem_solutions (M : MatrixAt I t) (D free : Finset I) (r : Word I)
    (a : Word (Fin t)) :
    a ∈ solutions M D free r ↔ ∀ i ∈ D, i ∉ free → r i = entry M a i := by simp [solutions]

private theorem leaf (ok : Survives M D) (r : Word I) :
    mass M D ∅ r = if Survives (append M r) D then 0 else 1 := by
  simp only [mass,empty_sdiff,card_empty,pow_zero,mul_one]
  have mem (a : Word (Fin t)) : a ∈ solutions M D ∅ r ↔ ∀ i ∈ D, r i = entry M a i := by
    simp [mem_solutions]
  split_ifs with h
  · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    exact fun a ha => (failure_iff ok r).mpr ⟨a,(mem a).mp ha⟩ h
  obtain ⟨a,ha⟩ := (failure_iff ok r).mp h
  refine card_eq_one.mpr ⟨a,?_⟩
  ext b
  rw [mem_singleton,mem]
  exact ⟨fun hb => unique_coeff ok r hb ha, fun e => e.symm ▸ ha⟩

private theorem child (M : MatrixAt I t) (D free : Finset I) (r : Word I)
    (i : I) (hi : i ∉ free) (b : ZMod 2) :
    solutions M D free (Function.update r i b) =
      (solutions M D (insert i free) r).filter fun a => i ∈ D → b = entry M a i := by
  ext a
  rw [mem_filter,mem_solutions,mem_solutions]
  constructor
  · intro h
    refine ⟨fun j hj u => ?_,fun hd => by simpa using h i hd hi⟩
    have ne := (not_or.mp (mt mem_insert.mpr u)).1
    simpa [ne] using h j hj (fun v => u (mem_insert_of_mem v))
  rintro ⟨h,v⟩ j hj u
  by_cases ne : j = i
  · subst j; simpa using v hj
  simpa [ne] using h j hj (by simp [ne,u])

theorem split_mass (M : MatrixAt I t) (D free : Finset I) (r : Word I)
    (i : I) (hi : i ∉ free) :
    mass M D free (Function.update r i 0) + mass M D free (Function.update r i 1) =
      mass M D (insert i free) r := by
  unfold mass
  rw [child M D free r i hi,child M D free r i hi,← add_mul]
  by_cases hd : i ∈ D
  · have e : insert i free \ D = free \ D := by ext j; simp; grind
    have eq : (solutions M D (insert i free) r).filter (fun a => i ∈ D → 1 = entry M a i) =
        (solutions M D (insert i free) r).filter (fun a => ¬ (i ∈ D → 0 = entry M a i)) := by
      ext a
      rcases binary (entry M a i) with h|h <;> simp [hd,h]
    rw [eq,card_filter_add_card_filter_not,e]
  · have e : insert i free \ D = insert i (free \ D) := by ext j; simp; grind
    rw [e,card_insert_of_notMem (by simp [hi]),pow_succ]
    simp [hd]; ring


def risk (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (free : Finset I) (r : Word I) := ∑ j ∈ R, mass M (cuts j) free r

def retain (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω) (r : Word I) :=
  R.filter fun j => mass M (cuts j) ∅ r = 0

private theorem split_risk (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (free : Finset I) (r : Word I) (i : I) (hi : i ∉ free) :
    risk M cuts R free (Function.update r i 0) + risk M cuts R free (Function.update r i 1) =
      risk M cuts R (insert i free) r := by
  rw [risk,risk,risk,← sum_add_distrib]
  exact sum_congr rfl fun j _ => split_mass M (cuts j) free r i hi

theorem losses (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (ok : ∀ j ∈ R, Survives M (cuts j)) (r : Word I) :
    risk M cuts R ∅ r = R.card - (retain M cuts R r).card := by
  have e := card_filter_add_card_filter_not (s := R) (fun j => mass M (cuts j) ∅ r = 0)
  rw [retain,← e,Nat.add_sub_cancel_left,card_filter,risk]
  apply sum_congr rfl; intro j hj
  rw [leaf (ok j hj)]; split <;> simp

theorem initial_risk (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (size : ∀ j, (cuts j).card = q) (r : Word I) :
    risk M cuts R univ r = R.card * (2 ^ t * 2 ^ (Fintype.card I - q)) := by
  have e (j : Ω) : solutions M (cuts j) univ r = univ := by ext; simp [mem_solutions]
  simp only [risk,mass,e,card_univ,card_sdiff_of_subset (subset_univ _),size]
  simp [Word,ZMod.card]

/-- Used in the correctness proof, not in the bit-selection rule. -/
def completions (free : Finset I) (r : Word I) :=
  univ.filter fun u : Word I => ∀ i ∉ free, u i = r i

private theorem fixed (free : Finset I) (r u : Word I) :
    u ∈ completions free r ↔ ∀ i ∉ free, u i = r i := by simp [completions]

private theorem branch (free : Finset I) (r : Word I) (i : I) (hi : i ∉ free)
    (b : ZMod 2) (u : Word I) :
    u ∈ completions free (Function.update r i b) ↔
      u ∈ completions (insert i free) r ∧ u i = b := by
  rw [fixed,fixed]
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by simpa using h i hi⟩
    have ne := (not_or.mp (mt mem_insert.mpr hj)).1
    simpa [ne] using h j (fun v => hj (mem_insert_of_mem v))
  · rintro ⟨h,hb⟩ j hj
    by_cases ne : j = i
    · subst j; simpa using hb
    simpa [ne] using h j (by simp [ne,hj])

/-- Exact conditional expectation of newly dropped occurrences equals
risk divided by 2^|free|. No independent-cut hypothesis is used. -/
theorem conditional (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (ok : ∀ j ∈ R, Survives M (cuts j)) (free : Finset I) (r : Word I) :
    (completions free r).card = 2 ^ free.card ∧
    risk M cuts R free r = ∑ u ∈ completions free r, (R.card - (retain M cuts R u).card) := by
  induction free using Finset.induction_on generalizing r with
  | empty =>
    have e : completions ∅ r = {r} := by ext u; simp [fixed,funext_iff]
    simp [e,losses M cuts R ok]
  | @insert i free hi ih =>
    have dis : Disjoint (completions free (Function.update r i 0))
        (completions free (Function.update r i 1)) := by
      rw [disjoint_left]
      intro u h₀ h₁
      exact zero_ne_one (((branch free r i hi 0 u).mp h₀).2.symm.trans
        ((branch free r i hi 1 u).mp h₁).2)
    have e : completions (insert i free) r = completions free (Function.update r i 0) ∪
        completions free (Function.update r i 1) := by
      ext u
      rw [mem_union,branch free r i hi,branch free r i hi,← and_or_left]
      simp [binary (u i)]
    rw [e,card_union_of_disjoint dis,sum_union dis,← split_risk M cuts R free r i hi,
      (ih _).1,(ih _).1,(ih _).2,(ih _).2,card_insert_of_notMem hi,pow_succ,mul_two]
    exact ⟨rfl,rfl⟩

/-- Both branches have the same denominator; a tie chooses bit zero. -/
def chooseBit (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (free : Finset I) (r : Word I) (i : I) : ZMod 2 :=
  if risk M cuts R free (Function.update r i 0) ≤ risk M cuts R free (Function.update r i 1)
    then 0 else 1

theorem bit_optimal (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (free : Finset I) (r : Word I) (i : I) :
    let p := fun b => risk M cuts R free (Function.update r i b)
    (∀ b, p (chooseBit M cuts R free r i) ≤ p b) ∧
      (p 0 = p 1 → chooseBit M cuts R free r i = 0) := by
  intro p
  change (∀ b, p (if p 0 ≤ p 1 then 0 else 1) ≤ p b) ∧
    (p 0 = p 1 → (if p 0 ≤ p 1 then (0:ZMod 2) else 1) = 0)
  split_ifs with h
  · exact ⟨fun b => (binary b).elim (fun e => e.symm ▸ le_rfl) (fun e => e.symm ▸ h), fun _ => rfl⟩
  · exact ⟨fun b => (binary b).elim (fun e => e.symm ▸ (le_of_not_ge h))
      (fun e => e.symm ▸ le_rfl), fun e => (h e.le).elim⟩

def finish (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω) :
    List I → Word I → Word I
  | [],r => r
  | i :: rest,r =>
    finish M cuts R rest (Function.update r i (chooseBit M cuts R rest.toFinset r i))

theorem finish_bound (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (order : List I) (nodup : order.Nodup) (r : Word I) :
    risk M cuts R ∅ (finish M cuts R order r) * 2 ^ order.length ≤
      risk M cuts R order.toFinset r := by
  induction order generalizing r with
  | nil => simp [finish]
  | cons i rest ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nodup
    have h : i ∉ rest.toFinset := by simpa using hi
    have win := (bit_optimal M cuts R rest.toFinset r i).1
    let next := Function.update r i (chooseBit M cuts R rest.toFinset r i)
    rw [finish,List.length_cons,List.toFinset_cons,pow_succ,← mul_assoc,
      ← split_risk M cuts R rest.toFinset r i h]
    exact (Nat.mul_le_mul_right 2 (ih nd next)).trans
      (by rw [mul_two]; exact Nat.add_le_add (win 0) (win 1))

variable [LinearOrder I]

def row (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω) :=
  finish M cuts R (univ.sort (· ≤ ·)) 0

theorem one_step (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (ok : ∀ j ∈ R, Survives M (cuts j)) (size : ∀ j, (cuts j).card = q)
    (hq : q ≤ Fintype.card I) :
    (R.card - (retain M cuts R (row M cuts R)).card) * 2 ^ q ≤ R.card * 2 ^ t := by
  have nd := sort_nodup (univ : Finset I) (· ≤ ·)
  have h := finish_bound M cuts R _ nd 0
  rw [← List.toFinset_card_of_nodup nd,sort_toFinset,card_univ,initial_risk M cuts R size,
    losses M cuts R ok] at h
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ (Fintype.card I - q))
  rw [mul_assoc,mul_comm (2 ^ q),Nat.pow_sub_mul_pow _ hq,mul_assoc]
  exact h

variable [Fintype Ω]

/-- Each new row is prepended; only the occurrence indices whose restricted
rank increases survive to the next iteration. -/
def build (cuts : Ω → Finset I) : (k : ℕ) → MatrixAt I k × Finset Ω
  | 0 => (0,univ)
  | k + 1 =>
    let p := build cuts k
    let r := row p.1 cuts p.2
    (append p.1 r, retain p.1 cuts p.2 r)

omit [LinearOrder I] [Fintype Ω] in
private theorem still_survives (M : MatrixAt I t) (cuts : Ω → Finset I) (R : Finset Ω)
    (ok : ∀ j ∈ R, Survives M (cuts j)) (r : Word I) :
    ∀ j ∈ retain M cuts R r, Survives (append M r) (cuts j) := by
  intro j hj
  obtain ⟨mem,zero⟩ := mem_filter.mp hj
  rw [leaf (ok j mem)] at zero
  split at zero
  · assumption
  · contradiction

variable [Nonempty Ω]

/-- Exact geometric loss, before substituting k = q - s. -/
theorem build_bound (cuts : Ω → Finset I) (size : ∀ j, (cuts j).card = q) (k : ℕ) :
    let p := build cuts k
    (∀ j ∈ p.2, Survives p.1 (cuts j)) ∧
      (Fintype.card Ω - p.2.card) * 2 ^ q + Fintype.card Ω ≤ Fintype.card Ω * 2 ^ k := by
  induction k with
  | zero =>
    constructor
    · intro j _ y; exact ⟨0,by simp,Subsingleton.elim _ _⟩
    · simp [build]
  | succ k ih =>
    obtain ⟨ok,bound⟩ := ih
    let p := build cuts k
    let r := row p.1 cuts p.2
    let R := retain p.1 cuts p.2 r
    refine ⟨still_survives p.1 cuts p.2 ok r,?_⟩
    obtain ⟨j⟩ := ‹Nonempty Ω›
    have hq := (size j).symm.trans_le (card_le_univ _)
    have step : (p.2.card - R.card) * 2 ^ q ≤ Fintype.card Ω * 2 ^ k :=
      (one_step p.1 cuts p.2 ok size hq).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    have sub : R.card ≤ p.2.card := card_le_card (filter_subset _ _)
    have old := card_le_univ p.2
    change (Fintype.card Ω - p.2.card) * 2 ^ q + Fintype.card Ω ≤ _ at bound
    change (Fintype.card Ω - R.card) * 2 ^ q + Fintype.card Ω ≤ _
    rw [show Fintype.card Ω - R.card = Fintype.card Ω - p.2.card + (p.2.card - R.card)
        by omega,add_mul,pow_succ,← mul_assoc]
    omega

/-- This includes q < s (no rows) and s = 0. The strict inequality also
proves nonemptiness without a separate promise about surviving cuts. -/
theorem dropped (cuts : Ω → Finset I) (size : ∀ j, (cuts j).card = q) (s : ℕ) :
    (Fintype.card Ω - (build cuts (q-s)).2.card) * 2 ^ s < Fintype.card Ω := by
  have pos := Fintype.card_pos (α := Ω)
  by_cases h : s ≤ q
  · have bound := (build_bound cuts size (q-s)).2
    refine Nat.lt_of_mul_lt_mul_right (show _ * 2 ^ (q-s) < _ * _ from ?_)
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le h]
    omega
  · rw [show q - s = 0 by omega]
    simp [build,pos]

/-- Public interface to the menu selector: every retained occurrence has
surjective syndrome restriction, with the original occurrence denominator. -/
theorem rank_menu (cuts : Ω → Finset I) (size : ∀ j, (cuts j).card = q) (s : ℕ) :
    let p := build cuts (q-s)
    Nonempty ↥p.2 ∧ (∀ j ∈ p.2, Survives p.1 (cuts j)) ∧
      (1 - ((2:ℝ) ^ s)⁻¹) * Fintype.card Ω ≤ (p.2.card : ℝ) := by
  intro p
  have d : (Fintype.card Ω - p.2.card) * 2 ^ s < Fintype.card Ω := dropped cuts size s
  have sub := card_le_univ p.2
  have keep : 0 < p.2.card := by
    have le := Nat.le_mul_of_pos_right (Fintype.card Ω - p.2.card)
      (by positivity : 0 < 2 ^ s)
    omega
  refine ⟨Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; exact keep),
    (build_bound cuts size (q-s)).1,?_⟩
  have rd : ((Fintype.card Ω : ℝ) - p.2.card) * 2 ^ s ≤ Fintype.card Ω := by
    rw [← Nat.cast_sub sub]; exact_mod_cast d.le
  have u := (le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ s)).mpr rd
  rw [sub_mul,one_mul,inv_mul_eq_div]
  linarith only [u]

/-- Use the actual row construction and the same surviving indices for
both the common query budget and the earliest empirical minimizer. -/
theorem constructed_selection [LinearOrder Ω] {U : Type*} [Fintype U] [Nonempty U]
    (cuts : Ω → Finset I) (size : ∀ j, (cuts j).card = q) (hs : 0 < s)
    (S : U → Word (Fin (q-s))) (small : SmallBias S ((2:ℝ)^s)⁻¹)
    (F : Word I → Bool) (g : ∀ i, Column (cuts i) → Option Bool)
    (valid : ∀ i, Valid F (cuts i) (g i)) {e : ℝ}
    (budget : FacetErosion.avg (fun i => missing (cuts i) (g i)) ≤ e) :
    let p := build cuts (q-s)
    let _ : Nonempty ↥p.2 := (rank_menu cuts size s).1
    let ans := fun j : Query p.1 S => F (input j)
    let menu := fun i : ↥p.2 => cuts i.val
    let W := menu (winner menu ans)
    Fintype.card (Query p.1 S) ≤ 2 ^ (Fintype.card I - q) * 2 ^ s * Fintype.card U ∧
      loss F W (candidate W ans) ≤ 3 * e / (2 * (1 - ((2:ℝ)^s)⁻¹)^2) := by
  intro p ne ans menu W
  have rank : ∀ j ∈ p.2, Survives p.1 (cuts j) := (rank_menu cuts size s).2.1
  have lt : ((2:ℝ)^s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hs.ne')
  constructor
  · obtain ⟨j⟩ := ne
    exact query_budget (rank j.val j.property) S (size _) (Fintype.card_fin _)
  · exact CylinderSelection.selected cuts p.2 rank (rank_menu cuts size s).2.2
      (by positivity) lt small F g (fun i _ => valid i) budget

#check constructed_selection
#print axioms constructed_selection
#check build_bound
#print axioms build_bound
#check dropped
#print axioms dropped
#check rank_menu
#print axioms rank_menu
#check conditional
#print axioms conditional
#check bit_optimal
#print axioms bit_optimal
#check one_step
#print axioms one_step
#check failure_iff
#print axioms failure_iff
#check split_mass
#print axioms split_mass
#check initial_risk
#print axioms initial_risk
#check losses
#print axioms losses
end LeakyCovers.CylinderRank
