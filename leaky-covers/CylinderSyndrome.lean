module

public import CylinderMixing
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace LeakyCovers.CylinderSyndrome
open Finset FacetErosion CylinderMixing Polynomial
open scoped Classical

/-! The syndrome multiset is indexed by all ordered field pairs. For a
nonzero parity mask its coefficient is exactly the fraction of roots of
one nonzero polynomial. No independence between output coordinates is used. -/

variable {F : Type*} [Field F] [Module (ZMod 2) F] {t s n q : ℕ}

def syndrome (t : ℕ) (π : F →ₗ[ZMod 2] ZMod 2) (p : F × F) : Word (Fin t) :=
  fun i => π (p.1 * p.2 ^ i.val)

def coeffs (F : Type*) [Field F] (a : Word (Fin t)) (i : Fin t) : F :=
  if a i = 0 then 0 else 1

def mask (F : Type*) [Field F] (a : Word (Fin t)) : F[X] :=
  ((degreeLTEquiv F t).symm (coeffs F a)).val

omit [Module (ZMod 2) F] in
theorem eval_mask (a : Word (Fin t)) (b : F) :
    eval b (mask F a) = ∑ i, coeffs F a i * b^i.val := by
  let p := (degreeLTEquiv F t).symm (coeffs F a)
  have e : degreeLTEquiv F t p = coeffs F a := LinearEquiv.apply_symm_apply ..
  change eval b p.val = _
  rw [eval_eq_sum_degreeLTEquiv p.property]
  simp only [show (⟨p.val,p.property⟩ : degreeLT F t) = p from rfl,e]

omit [Module (ZMod 2) F] in
theorem mask_ne (F : Type*) [Field F] {a : Word (Fin t)} (ne : a ≠ 0) :
    mask F a ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  change a i ≠ 0 at h
  intro eq
  have zero : (degreeLTEquiv F t).symm (coeffs F a) = 0 := Subtype.ext eq
  have bad := congrArg (degreeLTEquiv F t) zero
  rw [LinearEquiv.apply_symm_apply,map_zero] at bad
  simpa [coeffs,h] using congrFun bad i

omit [Module (ZMod 2) F] in
theorem mask_degree (F : Type*) [Field F] {a : Word (Fin t)} (ne : a ≠ 0) :
    (mask F a).natDegree < t :=
  (natDegree_lt_iff_degree_lt (mask_ne F ne)).mpr
    (mem_degreeLT.mp ((degreeLTEquiv F t).symm (coeffs F a)).property)

private def χ (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private theorem χ_add (x y : ZMod 2) : χ (x+y) = χ x * χ y := by
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;>
    simp [χ,show (1:ZMod 2)+1=0 by decide]

private theorem χ_sum (A : Finset (Fin t)) (f : Fin t → ZMod 2) :
    χ (∑ i ∈ A, f i) = ∏ i ∈ A, χ (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [χ]
  | insert i A hi ih => rw [sum_insert hi,prod_insert hi,χ_add,ih]

theorem parity_mask (π : F →ₗ[ZMod 2] ZMod 2) (a : Word (Fin t)) (x b : F) :
    parity a (syndrome t π (x,b)) =
      (if π (x * eval b (mask F a)) = 0 then (1:ℝ) else -1) := by
  change _ = χ _
  rw [parity,eval_mask,mul_sum,map_sum,χ_sum]
  apply prod_congr rfl; intro i _
  by_cases h : a i = 0 <;> simp [coeffs,h,χ,syndrome]

variable [Fintype F]

/-- Translation by `w/r` reverses the sign when `π w ≠ 0` and `r ≠ 0`. -/
theorem cancellation (π : F →ₗ[ZMod 2] ZMod 2) (nonzero : π ≠ 0) (r : F) :
    (∑ x : F, if π (x*r) = 0 then (1:ℝ) else -1) =
      if r = 0 then (Fintype.card F:ℝ) else 0 := by
  by_cases h : r = 0
  · simp [h]
  obtain ⟨w,hw⟩ : ∃ w, π w ≠ 0 := by
    by_contra! bad; exact nonzero (LinearMap.ext bad)
  let f := fun x => χ (π (x*r))
  have rev (x : F) : f (x+w/r) = -f x := by
    unfold f; rw [add_mul,div_mul_cancel₀ _ h,map_add,χ_add]; simp [χ,hw]
  have e : (∑ x, f (x+w/r)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (w/r)) f
  simp only [rev,sum_neg_distrib] at e
  rw [ite_eq_right h]; change (∑ x, f x) = 0; linarith

def rootsAt (F : Type*) [Field F] [Fintype F] (a : Word (Fin t)) :=
  univ.filter fun b => eval b (mask F a) = 0

omit [Module (ZMod 2) F] in
theorem root_count (F : Type*) [Field F] [Fintype F] {a : Word (Fin t)} (ne : a ≠ 0) :
    (rootsAt F a).card ≤ t-1 := by
  have sub : rootsAt F a ⊆ (mask F a).roots.toFinset := by
    intro b hb
    exact Multiset.mem_toFinset.mpr ((mem_roots (mask_ne F ne)).mpr (mem_filter.mp hb).2)
  have lt := mask_degree F ne
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (by omega)))

theorem bias_eq (π : F →ₗ[ZMod 2] ZMod 2) (nonzero : π ≠ 0) (a : Word (Fin t)) :
    bias (syndrome t π) a = (rootsAt F a).card / (Fintype.card F:ℝ) := by
  rw [bias,avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,sum_comm]
  simp only [parity_mask,cancellation π nonzero]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold rootsAt
  rw [mul_div_mul_right _ _ (by positivity)]

theorem small_bias (π : F →ₗ[ZMod 2] ZMod 2) (nonzero : π ≠ 0) {η : ℝ}
    (size : ((t-1:ℕ):ℝ) ≤ η * Fintype.card F) :
    SmallBias (syndrome t π) η := by
  intro a ne
  rw [bias_eq π nonzero,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr (root_count F ne)).trans size

omit [Fintype F] in
/-- The coordinate of a fixed basis is a nonzero functional, including
the degree-one field. Any choice of basis is admissible. -/
theorem coord_ne {d : ℕ} (B : Module.Basis (Fin d) (ZMod 2) F) (i : Fin d) :
    B.coord i ≠ 0 := by
  intro bad
  have e := DFunLike.congr_fun bad (B i)
  simp [Module.Basis.coord_apply] at e

def threshold (t s : ℕ) : ℕ := max 2 (t*2^s)
def dimension (t s : ℕ) := Nat.clog 2 (threshold t s)
def order (t s : ℕ) : ℕ := 2^dimension t s

theorem dim_pos (t s : ℕ) : 0 < dimension t s :=
  Nat.clog_pos (by norm_num) (by unfold threshold; omega)

theorem least (t s d : ℕ) : dimension t s ≤ d ↔ threshold t s ≤ 2^d :=
  Nat.clog_le_iff_le_pow (by norm_num)

theorem field_size (t s : ℕ) :
    threshold t s ≤ order t s ∧ order t s < 2*threshold t s := by
  refine ⟨Nat.le_pow_clog (by norm_num) _,?_⟩
  have p : 2^(dimension t s).pred < threshold t s :=
    Nat.pow_pred_clog_lt_self _ (by unfold threshold; omega)
  have e : order t s = 2^(dimension t s).pred*2 := by
    unfold order; rw [← pow_succ,Nat.pred_eq_sub_one,Nat.sub_add_cancel (dim_pos t s)]
  omega

def tolerance (s : ℕ) := 1/(2:ℝ)^s

theorem field_pairs (π : F →ₗ[ZMod 2] ZMod 2) (nonzero : π ≠ 0)
    (size : Fintype.card F = order t s) :
    SmallBias (syndrome t π) (tolerance s) ∧
    Fintype.card (F × F) = order t s ^ 2 ∧
    Fintype.card (F × F) < 4 * threshold t s ^ 2 := by
  have sizeEq : Fintype.card (F × F) = order t s ^ 2 := by rw [Fintype.card_prod,size,sq]
  refine ⟨small_bias π nonzero ?_,sizeEq,?_⟩
  · rw [size,tolerance,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (2^s) (Nat.sub_le t 1)).trans
      ((le_max_right _ _).trans (field_size t s).1)
  rw [sizeEq]
  have l := (field_size t s).2
  nlinarith

/-- Canonical field dimension. This choice is independent of any cut,
rank witness or function to be sampled. -/
abbrev Extension (t s : ℕ) := GaloisField 2 (dimension t s)

theorem field_dimension (t s : ℕ) :
    Module.finrank (ZMod 2) (Extension t s) = dimension t s :=
  GaloisField.finrank 2 (dim_pos t s).ne'

def basis (t s : ℕ) : Module.Basis (Fin (dimension t s)) (ZMod 2) (Extension t s) :=
  Module.finBasisOfFinrankEq _ _ (field_dimension t s)

def projection (t s : ℕ) : Extension t s →ₗ[ZMod 2] ZMod 2 :=
  (basis t s).coord ⟨0,dim_pos t s⟩

theorem projection_ne (t s : ℕ) : projection t s ≠ 0 := coord_ne _ _

theorem field_card (t s : ℕ) [Fintype (Extension t s)] :
    Fintype.card (Extension t s) = order t s := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 _ (dim_pos t s).ne'

def names (t s : ℕ) : Fin (order t s) ≃ Extension t s := by
  let _ : Fintype (Extension t s) := Fintype.ofFinite _
  exact (Fintype.equivFinOfCardEq (field_card t s)).symm

/-- Numbered pairs rather than the image set, preserving all repetitions. -/
abbrev Seed (t s : ℕ) := Fin (order t s) × Fin (order t s)

def words (t s : ℕ) (p : Seed t s) : Word (Fin t) :=
  syndrome t (projection t s) (names t s p.1,names t s p.2)

theorem seed_card (t s : ℕ) : Fintype.card (Seed t s) = order t s ^ 2 := by
  rw [Fintype.card_prod,Fintype.card_fin,sq]

theorem seed_nonempty (t s : ℕ) : Nonempty (Seed t s) :=
  Fintype.card_pos_iff.mp (by rw [seed_card]; unfold order; positivity)

theorem seed_bound (t s : ℕ) :
    Fintype.card (Seed t s) < 4 * threshold t s ^ 2 := by
  rw [seed_card]
  have l := (field_size t s).2
  nlinarith

theorem words_small (t s : ℕ) : SmallBias (words t s) (tolerance s) := by
  let _ : Fintype (Extension t s) := Fintype.ofFinite _
  have raw := (field_pairs (projection t s) (projection_ne t s) (field_card t s)).1
  let e := Equiv.prodCongr (names t s) (names t s)
  intro a na
  have eq : bias (words t s) a = bias (syndrome t (projection t s)) a := by
    unfold bias avg
    rw [Fintype.card_congr e]
    exact congrArg (· / (Fintype.card (Extension t s × Extension t s):ℝ))
      (Equiv.sum_comp e (fun p => parity a (syndrome t (projection t s) p)))
  rw [eq]; exact raw a na

variable {L : Type*} [Fintype L]

def renamed (e : L ≃ Fin t) (s : ℕ) (p : Seed t s) : Word L :=
  words t s p ∘ e

theorem renamed_small (e : L ≃ Fin t) (s : ℕ) :
    SmallBias (renamed e s) (tolerance s) := by
  intro a na
  have ne : a ∘ e.symm ≠ (0 : Word (Fin t)) := by
    intro h; apply na; funext i; simpa using congrFun h (e i)
  have eq (p : Seed t s) : parity a (renamed e s p) = parity (a ∘ e.symm) (words t s p) := by
    unfold parity
    rw [← Equiv.prod_comp e (fun i =>
      if (a ∘ e.symm) i = 0 ∨ words t s p i = 0 then (1:ℝ) else -1)]
    apply prod_congr rfl; intro i _
    by_cases h : a i = 0 <;> by_cases k : words t s p (e i) = 0 <;> simp [renamed,h,k]
  unfold bias; simp only [eq]; exact words_small t s _ ne

theorem tolerance_pos (s : ℕ) : 0 < tolerance s := by unfold tolerance; positivity

theorem tolerance_lt {s : ℕ} (hs : 0 < s) : tolerance s < 1 := by
  unfold tolerance
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) hs.ne'

/-- The total order of magnitude is one polynomial in `n` and `2^s`,
even for `q < s` or `q=0`. -/
def budget (n q s : ℕ) : ℕ := 2^(n-q)*(4*(max 2 (n*2^s))^2*2^s)

theorem query_cost (s : ℕ) (hq : q ≤ n) :
    Fintype.card (Seed (q-s) s) * 2^(n-(q-s)) ≤ budget n q s := by
  have sz : threshold (q-s) s ≤ max 2 (n*2^s) :=
    max_le_max le_rfl (Nat.mul_le_mul_right _ ((Nat.sub_le q s).trans hq))
  have c := (seed_bound (q-s) s).le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz 2))
  have p : 2^(n-(q-s)) ≤ (2:ℕ)^(n-q) * 2^s := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.mul_le_mul c p).trans_eq (by unfold budget; ring)

section Fibers
variable {X Y T C : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype C]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]
  {H : X →+ Word L} {J : Y →+ Word L} {K : T →+ Word L}

/-- Count the materialized lists from the mixing theorem over all common
exteriors. This is an equality before applying the polynomial bound. -/
theorem fiber_cost (hq : q ≤ n) (e : L ≃ Fin (q-s)) (left : Full H K) (right : Full J K)
    (offset : C → Word L) (size : Fintype.card (C × X × Y × T) = 2^n) :
    let count := ∑ c, (fiber (renamed e s) H J K (offset c)).card
    count = Fintype.card (Seed (q-s) s) * 2^(n-(q-s)) ∧ count ≤ budget n q s := by
  have := seed_nonempty (q-s) s
  intro count
  have rank : Fintype.card (Word L) = 2^(q-s) := by
    unfold Word; rw [Fintype.card_fun,ZMod.card,Fintype.card_congr e,Fintype.card_fin]
  have le : q-s ≤ n := (Nat.sub_le ..).trans hq
  have eq : count = Fintype.card (Seed (q-s) s) * 2^(n-(q-s)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card (Word L) by positivity)
    unfold count
    rw [mul_sum]
    simp only [(fun c => (fiber_law left right (renamed e s) (offset c)).1),sum_const,
      card_univ,smul_eq_mul]
    rw [rank,mul_left_comm,← pow_add,Nat.add_sub_of_le le,← size]
    simp only [Fintype.card_prod]; ring
  exact ⟨eq,eq.trans_le (query_cost s hq)⟩

end Fibers

theorem dim_bound (t s : ℕ) : dimension t s ≤ Nat.clog 2 (max 2 t) + s := by
  rw [least,pow_add]
  have b := Nat.le_pow_clog (by norm_num : 1 < 2) (max 2 t)
  apply max_le
  · exact ((le_max_left ..).trans b).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · exact Nat.mul_le_mul_right _ ((le_max_right ..).trans b)

/-- A streaming field implementation starts at `a` and uses one
multiplication per step, rather than exponentiating anew at every bit. -/
def state (a b : F) : ℕ → F
  | 0 => a
  | i+1 => state a b i * b

omit [Module (ZMod 2) F] [Fintype F] in
theorem state_eq (a b : F) (i : ℕ) : state a b i = a*b^i := by
  induction i with
  | zero => simp [state]
  | succ i ih => rw [state,ih,pow_succ,mul_assoc]

theorem streamed (p : Seed t s) (i : Fin t) :
    words t s p i = projection t s (state (names t s p.1) (names t s p.2) i.val) := by
  rw [state_eq]; rfl

theorem output_cost (t s : ℕ) :
    Fintype.card (Seed t s × Fin t) ≤ 4*(max 2 t)^2*(2^s)^2*t := by
  rw [Fintype.card_prod,Fintype.card_fin,seed_card]
  apply Nat.mul_le_mul_right
  have b : threshold t s ≤ max 2 t * 2^s :=
    max_le ((le_max_left ..).trans (Nat.le_mul_of_pos_right _ (by positivity)))
      (Nat.mul_le_mul_right _ (le_max_right ..))
  have u := (field_size t s).2.le.trans (Nat.mul_le_mul_left 2 b)
  exact (Nat.pow_le_pow_left u 2).trans_eq (by ring)

#check output_cost
#print axioms output_cost
#check streamed
#print axioms streamed
#check dim_bound
#print axioms dim_bound
#check projection_ne
#print axioms projection_ne
#check field_dimension
#print axioms field_dimension
#check words_small
#print axioms words_small
#check renamed_small
#print axioms renamed_small
#check query_cost
#print axioms query_cost
#check fiber_cost
#print axioms fiber_cost
#check seed_bound
#print axioms seed_bound
#check least
#print axioms least
#check cancellation
#print axioms cancellation
#check root_count
#print axioms root_count
#check bias_eq
#print axioms bias_eq
#check field_pairs
#print axioms field_pairs
end LeakyCovers.CylinderSyndrome
