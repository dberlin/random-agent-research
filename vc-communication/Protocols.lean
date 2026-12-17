module

public import Packing
public import VCCommunication

@[expose] public section

namespace VC
open Finset Real
noncomputable section

variable {X Y Z : Type} [DecidableEq Y] [DecidableEq Z] [Fintype Z]

def pull (Q : Test X Y) (c : Z → Y) : Test X Z := fun x => univ.filter fun z => c z ∈ Q x

/-- Shatterable columns cannot include two copies of the same column. -/
theorem pull_vc {Q : Test X Y} {d : ℕ} (hv : RowVC Q d) (c : Z → Y) : RowVC (pull Q c) d := by
  intro A
  rw [Finset.vcDim, Finset.sup_le_iff]
  intro S hS
  have sh := mem_shatterer.mp hS
  have inj : Set.InjOn c ↑S := by
    intro a ha b hb hab
    obtain ⟨r,hr,e⟩ := sh.exists_inter_eq_singleton ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    have aa : a ∈ S ∩ pull Q c x := by rw [e]; simp
    have ab : b ∈ S ∩ pull Q c x := by
      refine mem_inter.mpr ⟨hb,?_⟩
      simpa [pull,hab] using (mem_inter.mp aa).2
    rw [e] at ab; exact (mem_singleton.mp ab).symm
  have sy : (A.image Q).Shatters (S.image c) := by
    intro T ht
    obtain ⟨r,hr,e⟩ := sh (filter_subset (fun z => c z ∈ T) S)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine ⟨Q x, mem_image_of_mem _ hx, ?_⟩
    ext y
    by_cases hy : y ∈ S.image c
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have he : z ∈ S ∩ pull Q c x ↔ z ∈ S.filter (fun z => c z ∈ T) := by rw [e]
      simp only [pull, mem_inter, mem_filter, mem_univ, hz, true_and] at he
      rw [mem_inter, and_iff_right (mem_image_of_mem c hz)]; exact he
    · simp [hy, show y ∉ T from fun h => hy (ht h)]
  rw [← card_image_of_injOn inj]
  exact sy.card_le_vcDim.trans (hv A)

variable {d n m : ℕ}

def coeff (d : ℕ) : ℝ := (256:ℝ)^(2*d)
def degree (d : ℕ) : ℝ := ((8*d : ℕ) : ℝ)
def gap (d : ℕ) : ℝ := 1 / degree d

theorem rate_values (hd : 1 ≤ d) :
    Rates (1-gap d) (gap d) (coeff d) (degree d) ∧ 2*gap d ≤ 1 ∧
    4 ≤ ((128*d : ℕ) : ℝ) ∧ 16 ≤ ((128*d : ℕ) : ℝ)*gap d ∧ 1+8*coeff d ^ gap d = 33 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0:ℝ) < d := by linarith
  have pos : 0 < degree d := by unfold degree; positivity
  have large : 8 ≤ degree d := by unfold degree; push_cast; linarith
  have small : 2*gap d ≤ 1 := by unfold gap; rw [← mul_div_assoc, div_le_iff₀ pos]; linarith
  have he : degree d * gap d = 1 := by unfold gap; field_simp
  refine ⟨⟨by linarith,by unfold gap; positivity,by ring,he,one_le_pow₀ (by norm_num),by linarith⟩,
    small, by push_cast; linarith, ?_, ?_⟩
  · rw [show ((128*d : ℕ) : ℝ) = 16*degree d by unfold degree; push_cast; ring, mul_assoc,he,mul_one]
  · have e : coeff d = (4:ℝ)^(8*d) := by
      unfold coeff
      rw [show 8*d=4*(2*d) by omega, pow_mul (4:ℝ), show (4:ℝ)^4=256 by norm_num]
    unfold degree at he
    rw [e,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),he,Real.rpow_one]
    norm_num

/-- A protocol over the ordinary bit cubes, with the VC restriction on
    each node's row family, not on the target or a transcript. -/
inductive Protocol (n d : ℕ) : ℕ → Type where
  | leaf (v : ℝ) (hv : |v| ≤ 1) : Protocol n d 0
  | fork {m : ℕ} (Q : Test (Cube n) (Cube n)) (vc : RowVC Q d)
      (yes no : Protocol n d m) : Protocol n d (m+1)

def Protocol.eval {m : ℕ} (p : Protocol n d m) (x y : Cube n) : ℝ :=
  match p with
  | .leaf v _ => v
  | .fork Q _ yes no => if y ∈ Q x then yes.eval x y else no.eval x y

def Protocol.lift {m : ℕ} (hd : 1 ≤ d) (c : Z → Cube n) (p : Protocol n d m) :
    Tree (Cube n) Z (coeff d) (degree d) m :=
  match p with
  | .leaf v hv => .leaf v hv
  | .fork Q vc yes no => .fork (pull Q c) (nets_of_vc (pull_vc vc c) hd) (yes.lift hd c) (no.lift hd c)

theorem Protocol.eval_lift (hd : 1 ≤ d) (c : Z → Cube n) (p : Protocol n d m) (x : Cube n) (z : Z) :
    (p.lift hd c).eval x z = p.eval x (c z) := by
  induction p with
  | leaf => rfl
  | fork Q vc yes no hy hn => simp [lift, eval, Tree.eval, pull, hy, hn]

theorem vc_inner_product (hd : 1 ≤ d) (p : Protocol n d m) :
    |rect univ univ (fun x y => ip n x y * p.eval x y)| ≤
      (33:ℝ)^m * (2^n:ℝ) * (2^n:ℝ)^(1-gap d) := by
  obtain ⟨h,hs,_,_,hc⟩ := rate_values hd
  have le := inner_product h (by linarith) (p.lift hd id)
  simp only [Protocol.eval_lift, id, cost, hc, card_univ, Cube, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.sqrt_eq_rpow] at le
  exact le.trans_eq (by rw [show ∀ a b c : ℝ, a*b*(c*b) = a*b^2*c by intros; ring,
    sq_sqrt (by positivity)])

/-- Public coins independent of both inputs. Each summand is the
    unnormalised signed correlation of the tree selected by the coins. -/
theorem randomized_inner_product {I : Type} [Fintype I] (hd : 1 ≤ d)
    (p : I → Protocol n d m) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    |∑ i, w i * rect univ univ (fun x y => ip n x y * (p i).eval x y)| ≤
      (33:ℝ)^m * (2^n:ℝ) * (2^n:ℝ)^(1-gap d) := by
  let L := (33:ℝ)^m * (2^n:ℝ) * (2^n:ℝ)^(1-gap d)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (show (∑ i, w i * L) ≤ L by
    rw [← sum_mul, total, one_mul]))
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (vc_inner_product hd (p i)) (hw i)

def bits {k : ℕ} (y : Columns k n) : Cube n := fun i => (y i).isNone

def DisjointBits (x y : Cube n) := ∀ i, y i = true → x i = false

private theorem swap_pow (a : ℝ) (ha : 0 ≤ a) (r : ℝ) (n : ℕ) : (a^n)^r = (a^r)^n := by
  rw [← Real.rpow_natCast a, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

theorem vc_disjointness {I : Type} [Fintype I] (hd : 1 ≤ d) (p : I → Protocol n d m)
    (sound : ∀ x y, ¬ DisjointBits x y → ∀ i, (p i).eval x y = 0)
    (cover : ∀ x y, DisjointBits x y → 1 ≤ ∑ i, (p i).eval x y) :
    let k := ((128*d : ℕ) : ℝ)
    (2*(k+1))^n ≤ (Fintype.card I : ℝ) * ((33:ℝ)^m * (2*√k*√(k+1))^n) := by
  obtain ⟨h,hs,hk,hkd,hc⟩ := rate_values hd
  let k := 128*d
  have eq (x : Cube n) (y : Columns k n) : DisjointBits x (bits y) ↔ Apart x y := by
    simp [DisjointBits, bits, Apart]
  have le := disjointness h hs hk hkd (fun i => (p i).lift hd bits)
    (fun x y hx i => by rw [Protocol.eval_lift]; exact sound _ _ (mt (eq x y).mp hx) i)
    (fun x y hx => by simp_rw [Protocol.eval_lift]; exact cover _ _ ((eq x y).mpr hx))
  change (2*((k:ℝ)+1))^n ≤ (Fintype.card I : ℝ) * ((33:ℝ)^m * (2*√(k:ℝ)*√((k:ℝ)+1))^n)
  refine le.trans_eq ?_
  rw [hc]; congr 1
  have sz : Fintype.card (Columns k n) = (k+1)^n := by simp [Columns]
  have sx : Fintype.card (Cube n) = 2^n := by simp [Cube]
  unfold cost
  rw [card_univ,card_univ,sx,sz]
  push_cast
  have hp : 0 ≤ (2:ℝ)^gap d := by positivity
  rw [Real.sqrt_eq_rpow, swap_pow (base k (gap d)) (by unfold base; positivity),
    swap_pow 2 (by norm_num), swap_pow ((k:ℝ)+1) (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  unfold base
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hp]
  have e : (2:ℝ)^gap d * (2:ℝ)^(1-gap d) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), show gap d+(1-gap d)=1 by ring, Real.rpow_one]
  rw [mul_assoc ((33:ℝ)^m), ← mul_assoc ((√(k:ℝ)*2^gap d)^n), ← mul_pow, ← mul_pow]
  have idn : √(k:ℝ) * (2:ℝ)^gap d * 2^(1-gap d) * √((k:ℝ)+1) = 2*√(k:ℝ)*√((k:ℝ)+1) := by
    rw [mul_assoc (√(k:ℝ)), e, mul_comm (√(k:ℝ))]
  rw [idn]

section Bounds
open scoped Classical
variable {I : Type} [Fintype I] (p : I → Protocol n d m) (w : I → ℝ)

/-- Uniform input distribution, with the protocol selected independently. -/
def correlation :=
  (∑ i, w i * rect univ univ (fun x y => ip n x y * (p i).eval x y)) / ((2:ℝ)^n)^2

theorem uniform_inner_product (hd : 1 ≤ d) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    |correlation p w| ≤ (33:ℝ)^m * (2:ℝ)^(-(gap d * n)) := by
  unfold correlation
  rw [abs_div, abs_of_pos (by positivity : 0 < ((2:ℝ)^n)^2), div_le_iff₀ (by positivity)]
  apply (randomized_inner_product hd p w hw total).trans_eq
  rw [mul_comm (gap d), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_sub (by positivity : 0 < (2:ℝ)^n), Real.rpow_one]
  ring

def error (x y : Cube n) := ∑ i, if (p i).eval x y = ip n x y then 0 else w i

theorem Protocol.bound (q : Protocol n d m) (x y : Cube n) : |q.eval x y| ≤ 1 := by
  induction q with
  | leaf _ hv => exact hv
  | fork _ _ _ _ a b => rw [eval]; split <;> assumption

private theorem margin {ε : ℝ} (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (err : ∀ x y, error p w x y ≤ ε) (x y : Cube n) :
    1 - 2*ε ≤ ∑ i, w i * (ip n x y * (p i).eval x y) := by
  have lower : 1 - 2*ε ≤ (∑ i, w i) - 2 * error p w x y := by
    rw [total]; linarith [err x y]
  apply lower.trans
  unfold error
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  split
  next e =>
    rw [e, ← sq, ← sq_abs, (ip_signs n).unit]
    ring_nf
    exact le_rfl
  next =>
    have h : |ip n x y * (p i).eval x y| ≤ 1 := by
      rw [abs_mul, (ip_signs n).unit, one_mul]
      exact (p i).bound x y
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 (hw i)]

/-- The pointwise error bound, without any averaging assumption on bad inputs. -/
theorem worst_error_bound {ε : ℝ} (hd : 1 ≤ d)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (err : ∀ x y, error p w x y ≤ ε) :
    (1 - 2*ε) * (2:ℝ)^(gap d * n) ≤ (33:ℝ)^m := by
  have h : 1 - 2*ε ≤ correlation p w := by
    unfold correlation
    rw [le_div_iff₀ (by positivity)]
    have size : Fintype.card (Cube n) = 2^n := by simp [Cube]
    calc
      _ = ∑ _x : Cube n, ∑ _y : Cube n, (1 - 2*ε) := by simp [size]; ring
      _ ≤ ∑ x, ∑ y, ∑ i, w i * (ip n x y * (p i).eval x y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => margin p w hw total err x y
      _ = _ := by
        simp only [rect, mul_sum]
        symm
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
  have a := (h.trans (le_abs_self _)).trans (uniform_inner_product p w hd hw total)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at a
  exact (le_div_iff₀ (by positivity)).mp a

/-- One certificate selects one Boolean tree. The cover is an ordinary
existential acceptance condition, so overlapping proofs are permitted. -/
theorem nondeterministic_bound {b : ℕ} (hd : 1 ≤ d) (count : Fintype.card I ≤ 2^b)
    (boolean : ∀ i x y, (p i).eval x y = 0 ∨ (p i).eval x y = 1)
    (correct : ∀ x y, DisjointBits x y ↔ ∃ i, (p i).eval x y = 1) :
    (1 + 1 / (128 * (d:ℝ))) ^ ((n:ℝ)/2) ≤ (2:ℝ)^b * 33^m := by
  have sound (x y) (h : ¬ DisjointBits x y) (i) : (p i).eval x y = 0 :=
    (boolean i x y).resolve_right fun e => h ((correct x y).mpr ⟨i,e⟩)
  have cover (x y) (h : DisjointBits x y) : 1 ≤ ∑ i, (p i).eval x y := by
    obtain ⟨i,hi⟩ := (correct _ _).mp h
    apply hi.ge.trans
    apply single_le_sum (f := fun j => (p j).eval x y) _ (mem_univ i)
    intro j _
    rcases boolean j x y with e|e <;> rw [e]
    norm_num
  let k := 128 * (d:ℝ)
  have hk : 0 < k := by unfold k; positivity
  have h := vc_disjointness hd p sound cover
  push_cast at h
  change (2*(k+1))^n ≤ (Fintype.card I : ℝ) * ((33:ℝ)^m * (2*√k*√(k+1))^n) at h
  have ratio : √(1 + 1/k) * (2*√k*√(k+1)) = 2*(k+1) := by
    rw [show 1 + 1/k = (k+1)/k by field_simp, Real.sqrt_div (by positivity)]
    have hne := Real.sqrt_pos.mpr hk
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ k+1 by positivity)]
  change (1 + 1/k)^((n:ℝ)/2) ≤ _
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*√k*√(k+1))^n)
  rw [← mul_pow, ratio, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))

theorem disjointness_cost {b : ℕ} (hd : 1 ≤ d) (count : Fintype.card I ≤ 2^b)
    (boolean : ∀ i x y, (p i).eval x y = 0 ∨ (p i).eval x y = 1)
    (correct : ∀ x y, DisjointBits x y ↔ ∃ i, (p i).eval x y = 1) :
    n ≤ 8256 * d * (b + m) := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (0:ℝ) < d := by linarith
  let u := 1 + 1 / (128*(d:ℝ))
  have pos : 0 < u := by unfold u; positivity
  have rate : 1 / (129*(d:ℝ)) ≤ log u := by
    apply le_trans _ (one_sub_inv_le_log_of_pos pos)
    have eq : 1 - u⁻¹ = 1 / (128*(d:ℝ) + 1) := by
      unfold u; field_simp; ring
    rw [eq]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have l := log_le_log (by positivity) (nondeterministic_bound p hd count boolean correct)
  rw [log_rpow pos, log_mul (by positivity) (by positivity),log_pow,log_pow] at l
  have upper : (n:ℝ)/2 * (1 / (129*(d:ℝ))) ≤ 32*(b+m : ℝ) := by
    apply (mul_le_mul_of_nonneg_left rate (by positivity : 0 ≤ (n:ℝ)/2)).trans
    apply l.trans
    have two := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have large := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33)
    linarith [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) b]
  field_simp at upper
  exact_mod_cast (show (n:ℝ) ≤ 8256*d*(b+m) by linarith)

private theorem positive_depth {ε : ℝ} (hn : 1 ≤ n) (he : ε < 1/2)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (err : ∀ x y, error p w x y ≤ ε) : 1 ≤ m := by
  by_contra! bad
  obtain rfl : m = 0 := by omega
  let j : Fin n := ⟨0,hn⟩
  let x : Cube n := fun i => decide (i = j)
  let z : Cube n := fun _ => false
  have plus : ip n z x = 1 := by simp [ip,tensor,phase,z]
  have minus : ip n x x = -1 := by
    unfold ip tensor
    rw [prod_eq_single_of_mem j (mem_univ _)]
    · simp [x,phase]
    · intro i _ ne; simp [x,phase,ne]
  have constant (i : I) : (p i).eval x x = (p i).eval z x := by cases p i; rfl
  have a := margin p w hw total err z x
  have b := margin p w hw total err x x
  simp only [plus,one_mul] at a
  simp only [minus,constant,neg_one_mul,mul_neg,sum_neg_distrib] at b
  linarith

theorem inner_product_cost {ε : ℝ} (hd : 1 ≤ d) (hn : d ≤ n) (he : ε < 1/2)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (err : ∀ x y, error p w x y ≤ ε) :
    (n:ℝ) ≤ 16 * (32 + |log (1-2*ε)|) * d * m := by
  have h : 0 < 1-2*ε := by linarith
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast positive_depth p w (hd.trans hn) he hw total err
  have l := log_le_log (by positivity) (worst_error_bound p w hd hw total err)
  rw [log_mul h.ne' (by positivity), log_rpow (by norm_num), log_pow] at l
  have ln2 : 1/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    linarith
  have rate : gap d * n * (1/2) ≤ (32 + |log (1-2*ε)|) * m := by
    have ln33 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33)
    linarith [mul_le_mul_of_nonneg_left ln2
        (show 0 ≤ gap d * n by unfold gap degree; positivity),
      mul_le_mul_of_nonneg_left ln33 (Nat.cast_nonneg (α := ℝ) m),
      neg_le_abs (log (1-2*ε)), mul_le_mul_of_nonneg_left m1 (abs_nonneg (log (1-2*ε)))]
  unfold gap degree at rate
  push_cast at rate
  field_simp at rate
  linarith

#print axioms disjointness_cost
#print axioms inner_product_cost
#print axioms uniform_inner_product
#print axioms worst_error_bound
#print axioms nondeterministic_bound
end Bounds

section Blocks
open scoped Classical

/-- At most `2^d` different row patterns suffice to bound VC dimension. -/
private theorem block_vc (S : Finset (Fin n)) (hs : S.card ≤ d)
    (Q : Test (Cube n) (Cube n)) (locality : ∀ x z, (∀ i ∈ S, x i = z i) → Q x = Q z) :
    RowVC Q d := by
  intro A
  let extend (u : S → Bool) : Cube n := fun i => if hi : i ∈ S then u ⟨i,hi⟩ else false
  have patterns : (A.image Q).card ≤ 2^d := by
    have sub : A.image Q ⊆ univ.image (fun u => Q (extend u)) := by
      intro r hr
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      refine mem_image.mpr ⟨fun i => x i,mem_univ _,locality _ _ ?_⟩
      intro i hi; simp [extend,hi]
    apply (card_le_card sub).trans
    apply card_image_le.trans
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hs
  rw [vcDim,Finset.sup_le_iff]
  intro T ht
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [← card_powerset]
  exact (card_le_card_of_surjOn (fun r => T ∩ r)
    (fun _ h => mem_shatterer.mp ht (mem_powerset.mp h))).trans patterns

private def Protocol.scale {m : ℕ} (a : ℝ) (ha : |a| ≤ 1) : Protocol n d m → Protocol n d m
  | .leaf v hv => .leaf (a*v) (by
      rw [abs_mul]; exact (mul_le_mul ha hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  | .fork Q vc yes no => .fork Q vc (yes.scale a ha) (no.scale a ha)

private theorem Protocol.eval_scale (a : ℝ) (ha : |a| ≤ 1) (q : Protocol n d m) (x y : Cube n) :
    (q.scale a ha).eval x y = a * q.eval x y := by
  induction q with
  | leaf => rfl
  | fork _ _ _ _ hy hn => simp only [scale,eval,hy,hn]; split <;> rfl

private def block (v : ℝ) (S : Finset (Fin n)) (x y : Cube n) :=
  ∏ i ∈ S, if x i && y i then v else 1

private theorem block_range {v : ℝ} (hv : v = 0 ∨ v = -1) (S : Finset (Fin n)) (x y : Cube n) :
    block v S x y = 1 ∨ block v S x y = v := by
  induction S using Finset.induction_on with
  | empty => simp [block]
  | @insert i S hi ih =>
    unfold block at *
    rw [prod_insert hi]
    split
    · rcases ih with h | h <;> rw [h] <;> rcases hv with rfl|rfl <;> norm_num
    · simpa using ih

/-- The zero multiplier tests disjointness and the negative multiplier gives parity. -/
private theorem block_protocol {v : ℝ} (hv : v = 0 ∨ v = -1)
    (S : Finset (Fin n)) (size : S.card ≤ m*d) :
    ∃ q : Protocol n d m, ∀ x y, q.eval x y = block v S x y := by
  induction m generalizing S with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp (by simpa using size)
    exact ⟨.leaf 1 (by norm_num),fun x y => by simp [e,Protocol.eval,block]⟩
  | succ m ih =>
    obtain ⟨T,sub,ht⟩ := exists_subset_card_eq (min_le_right d S.card)
    have rem : (S \ T).card ≤ m*d := by
      rw [card_sdiff_of_subset sub, ht]; rw [Nat.succ_mul] at size; omega
    obtain ⟨q,hq⟩ := ih _ rem
    let Q : Test (Cube n) (Cube n) := fun x => univ.filter fun y => block v T x y = 1
    have vc : RowVC Q d := by
      apply block_vc T (ht.le.trans (min_le_left _ _))
      intro x z h
      apply filter_congr
      intro y _
      have eq : block v T x y = block v T z y := prod_congr rfl fun i hi => by rw [h i hi]
      rw [eq]
    have abs : |v| ≤ 1 := by rcases hv with rfl|rfl <;> norm_num
    refine ⟨.fork Q vc q (q.scale v abs),fun x y => ?_⟩
    have split : block v S x y = block v T x y * block v (S \ T) x y := by
      rw [mul_comm]; exact (prod_sdiff sub).symm
    rw [Protocol.eval, Protocol.eval_scale, hq, split]
    simp only [Q,mem_filter,mem_univ,true_and]
    split
    next h => rw [h,one_mul]
    next h => rw [(block_range hv T x y).resolve_left h]

/-- Deterministic exact trees of depth `⌈n/d⌉`, hence also randomized
and nondeterministic upper bounds with no coins or certificate bits needed. -/
theorem block_upper (n : ℕ) (hd : 1 ≤ d) :
    ∃ a b : Protocol n d ((n+d-1)/d),
      (∀ x y, a.eval x y = if DisjointBits x y then 1 else 0) ∧
      (∀ x y, b.eval x y = ip n x y) ∧ ((n+d-1)/d)*d ≤ n+d-1 := by
  have size : (univ : Finset (Fin n)).card ≤ ((n+d-1)/d)*d := by
    rw [card_univ,Fintype.card_fin,Nat.mul_comm]
    have := Nat.div_add_mod (n+d-1) d
    have := Nat.mod_lt (n+d-1) hd
    omega
  obtain ⟨a,ha⟩ := block_protocol (Or.inl rfl) _ size
  obtain ⟨b,hb⟩ := block_protocol (Or.inr rfl) _ size
  refine ⟨a,b,fun x y => ?_,hb,by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _⟩
  rw [ha]
  split
  next h =>
    apply prod_eq_one
    intro i _
    cases e : y i
    · simp
    · simp [h i e]
  next h =>
    unfold DisjointBits at h
    push Not at h
    obtain ⟨i,hy,hx⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hy,Bool.eq_true_of_not_eq_false hx])

/-- An ordinary, possibly unbalanced, adaptive tree. -/
inductive Strategy (n d : ℕ) where
  | leaf (v : ℝ) (hv : |v| ≤ 1)
  | fork (Q : Test (Cube n) (Cube n)) (vc : RowVC Q d) (yes no : Strategy n d)

namespace Strategy
def depth : Strategy n d → ℕ
  | .leaf .. => 0
  | .fork _ _ l r => max l.depth r.depth + 1

def eval : Strategy n d → Cube n → Cube n → ℝ
  | .leaf v _, _, _ => v
  | .fork Q _ l r, x, y => if y ∈ Q x then l.eval x y else r.eval x y

theorem pad (s : Strategy n d) (h : s.depth ≤ m) :
    ∃ p : Protocol n d m, ∀ x y, p.eval x y = s.eval x y := by
  induction s generalizing m with
  | leaf v hv =>
    induction m with
    | zero => exact ⟨.leaf v hv,fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨q,hq⟩ := ih (Nat.zero_le _)
      have vc : RowVC (fun _ : Cube n => (∅ : Finset (Cube n))) d :=
        block_vc ∅ (by simp) _ (fun _ _ _ => rfl)
      exact ⟨.fork _ vc q q,fun x y => by simp [Protocol.eval,hq]⟩
  | fork Q vc l r il ir =>
    cases m with
    | zero => simp [depth] at h
    | succ m =>
      have both := max_le_iff.mp (Nat.le_of_succ_le_succ h)
      obtain ⟨a,ha⟩ := il both.1
      obtain ⟨b,hb⟩ := ir both.2
      exact ⟨.fork Q vc a b,fun x y => by simp only [Protocol.eval,eval,ha,hb]⟩

/-- Coin and certificate choices can all be padded simultaneously, without
changing their indices, their distribution, or any leaf value. -/
theorem pad_family {I : Type} (s : I → Strategy n d) (h : ∀ i, (s i).depth ≤ m) :
    ∃ p : I → Protocol n d m, ∀ i x y, (p i).eval x y = (s i).eval x y :=
  Classical.axiomOfChoice (fun i => (s i).pad (h i))

#print axioms pad_family
end Strategy

#print axioms block_upper
end Blocks

#print axioms vc_inner_product
#print axioms randomized_inner_product
#print axioms vc_disjointness
end
end VC
