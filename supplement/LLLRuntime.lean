import LLLSearch
import LLLInteger
import LLLSchedule

/-! A public-data implementation of noisy recovery, with a streaming maximum
rather than a union of all windows. Costs are in padded binary arithmetic
instructions calibrated in `LLLPrep`. No hidden divisor, matrix determinant,
quotient enumeration, or real arithmetic is evaluated. -/

namespace NoisyRecovery.Runtime
open Finset LLL

variable (u : Public)

def center (p : Prep) (i : ℕ) := (2*u.K + 2*i + 1) * p.B

/-- The six powers, falling factorials and scalar products of one cell. -/
def cell (p : Prep) (shift : ℤ) (i j : Fin u.rank) : ℤ × ℕ :=
  let a := power u.N (u.rank/2-j.val)
  let b := power u.R (u.rank-j.val)
  let c := power u.M (p.k-j.val)
  let s := power p.s (u.rank-1-j.val)
  let t := power p.B i.val
  let w := power shift (j.val-i.val)
  let z := binom j.val i.val
  (a.1*b.1*c.1*s.1*t.1*w.1*z.1,a.2+b.2+c.2+s.2+t.2+w.2+z.2+24)

def build (p : Prep) (i : ℕ) : Mat u.rank × ℕ :=
  let w : ℤ := (center u p i : ℤ) - p.s*(p.c:ℤ)
  let a := dense (Matrix.of (cell u p w))
  (dense (Matrix.of fun l j => (a l j).1), 10 + ∑ l, ∑ j, (a l j).2)

def buildOps (d : ℕ) := 10 + d * (d * (33 + 34*d))

def canonical := Prep.mk u.B u.c u.k u.s

theorem build_spec (i : ℕ) : (build u (canonical u) i).1 = u.matrix i ∧
    (build u (canonical u) i).2 ≤ buildOps u.rank := by
  constructor
  · ext l j
    simp [build, cell, canonical, center, Public.matrix, Public.center, Public.coeffMatrix, Public.scale]
  · simp only [build, dense_eq, Matrix.of_apply, buildOps]
    apply Nat.add_le_add_left
    have bound {c : ℕ} {g : Fin u.rank → ℕ} (h : ∀ l, g l ≤ c) : ∑ l, g l ≤ u.rank*c := by
      simpa using sum_le_card_nsmul univ g c (fun l _ => h l)
    apply bound; intro l; apply bound; intro j
    have := u.k_le
    simp only [cell, canonical, power_eq, binom_eq]; omega

/-- Padded dense instruction schedule. A dot product has `d` loads,
multiplies and accumulations plus loop control. Gram formation uses d²
products; projection to the actual vector uses d. The initialization uses
one pivot table per column and a final diagonal/quotient table. Each row
reduction or exchange writes b, μ and B once. A cell slot contains 64
scalar instructions: enough for four index tests, a swap, reads, arithmetic
(including a rounded quotient or the Lovász test), writes and control.
The outer loop reserves control slots even for passes doing no row work. -/
def denseOps (d passes rewrites : ℕ) :=
  (d*d+d)*(8*d+4) + 64*(d+1)^2*(d+4+rewrites) + (passes+1)*(16*d+32)

def latticeOps (d b : ℕ) := denseOps d (fuel d b) (fuel d b*(d+1))

def lattice {d : ℕ} (A : Mat d) (hd : 0 < d) : Vec d × ℕ :=
  let z := reduce A
  (tab (A.mulVec (z.1.1.b ⟨0,hd⟩)), denseOps d (fuel d (bits A)) z.2)

theorem lattice_spec {d : ℕ} (A : Mat d) (hd : 0 < d) (ha : A.det ≠ 0) :
    (lattice A hd).1 = first A hd ∧ (lattice A hd).2 ≤ latticeOps d (bits A) := by
  refine ⟨by simp only [lattice,first,dense_eq], ?_⟩
  have h := (reduce_spec A ha).2.2.2
  simp only [lattice,latticeOps,denseOps]; gcongr

def window (p : Prep) (i : ℕ) : ℕ × ℕ :=
  let a := build u p i
  let v := lattice a.1 u.rank_pos
  let f := eval p.B p.s (center u p i) v.1
  let l := frontier f u.rank 0 p.B.size
  let z := finish u.N f l.1
  (z.1, a.2 + v.2 + l.2 + z.2 + 12)

def matrixBits (L d : ℕ) := 9*L*d + 1

def windowOps (L d : ℕ) := buildOps d + latticeOps d (matrixBits L d) +
  (1 + L*levelOps d) + (1 + d^2*(evalOps d+10)) + 12

def hits (i : ℕ) :=
  (Roots.search (u.test (u.vector reducer i) i) u.rank u.B.size).filter
    fun x => 1 < x ∧ x < u.N ∧ x ∣ u.N

theorem bsize : u.B.size ≤ input u :=
  (Nat.size_le_size (Nat.sqrt_le_self u.N)).trans (input_fields u).1

theorem matrix_bound {i} (hi : i < u.K) : bits (u.matrix i) ≤ matrixBits (input u) u.rank := by
  refine Finset.sup_le_iff.mpr fun l _ => Finset.sup_le_iff.mpr fun j _ => (u.entry_bits hi l j).trans ?_
  unfold matrixBits; have := length_le u; gcongr

theorem window_spec {i} (hi : i < u.K) :
    (window u (canonical u) i).1 = (hits u i).sup id ∧
    (window u (canonical u) i).2 ≤ windowOps (input u) u.rank := by
  obtain ⟨a,ca⟩ := build_spec u i
  obtain ⟨v,cv⟩ := lattice_spec (u.matrix i) u.rank_pos (by rw [u.matrix_det]; exact_mod_cast u.volume_pos.ne')
  change (lattice (u.matrix i) u.rank_pos).1 = u.vector reducer i at v
  let f := eval u.B u.s (u.center i) (u.vector reducer i)
  have hf (x) : (f x).2 ≤ evalOps u.rank := (eval_spec ..).2
  have fe : (fun x => (f x).1) = u.test (u.vector reducer i) i := funext fun x => (eval_spec ..).1
  have lev (n m) : (Roots.boxes (fun x => (f x).1) u.rank n m).card ≤ u.rank^2 := by
    rw [fe]; exact u.level_bound reducer i n m
  obtain ⟨len,cl⟩ := frontier_spec hf lev 0 u.B.size
  obtain ⟨e,cz⟩ := finish_spec hf u.N (frontier f u.rank 0 u.B.size).1
  have el := (frontier_eq f u.rank 0 u.B.size).2
  rw [fe] at el
  simp only [window, a, v]
  constructor
  · change (finish u.N f (frontier f u.rank 0 u.B.size).1).1 = _
    rw [e, el, hits, Roots.search, filter_filter]
    simp only [show ∀ x, (f x).1 = u.test (u.vector reducer i) i x from congrFun fe]
  · change (build u (canonical u) i).2 + (lattice (u.matrix i) u.rank_pos).2 +
      (frontier f u.rank 0 u.B.size).2 + (finish u.N f (frontier f u.rank 0 u.B.size).1).2 + 12 ≤ _
    have bv := matrix_bound u hi
    have cv' : (lattice (u.matrix i) u.rank_pos).2 ≤ latticeOps u.rank (matrixBits (input u) u.rank) := by
      apply cv.trans; unfold latticeOps denseOps fuel beta; gcongr
    unfold windowOps
    apply Nat.add_le_add_right
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ca cv') (cl.trans ?_)) (cz.trans ?_)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bsize u)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _

/-- Each window is consumed before the next. No global deduplication cost. -/
def scan (p : Prep) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | m+1 =>
    let x := scan p m
    let y := window u p m
    (max y.1 x.1, x.2+y.2+4)

def perWindow (L : ℕ) := windowOps L (16*L) + 4

theorem scan_spec {m} (hm : m ≤ u.K) :
    (scan u (canonical u) m).1 = ((range m).biUnion (hits u)).sup id ∧
    (scan u (canonical u) m).2 ≤ 1 + m * perWindow (input u) := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    obtain ⟨x,cx⟩ := ih (by omega)
    obtain ⟨y,cy⟩ := window_spec u hm
    rw [scan, range_add_one, biUnion_insert, sup_union]
    refine ⟨by dsimp only; rw [x,y], ?_⟩
    have h := rank_le u
    have cy' : (window u (canonical u) m).2 + 4 ≤ perWindow (input u) := by
      apply Nat.add_le_add_right; apply cy.trans
      unfold windowOps buildOps latticeOps matrixBits denseOps fuel beta levelOps liveOps diffOps evalOps
      gcongr
    dsimp only; rw [Nat.succ_mul]; omega

/-- A scalar expression in the largest dense kernel (the exchange) has
fewer than 16 binary operations on any path. Cross multiplication and
addition take at most `2w+1` bits before reduction. The remaining terms
cover extended Euclid, matrix powers, differences and shifted evaluations. -/
def word (L : ℕ) :=
  let d := 16*L
  let w := width d (matrixBits L d)
  2^16 * (w + (2*L+2)*(L+1) + (20*L+4*d+16)*(d+1) + 32)

theorem table_word {i} (hi : i < u.K) :
    2^16 * (width u.rank (bits (u.matrix i)) + 1) ≤ word (input u) := by
  have h := rank_le u
  have hb := matrix_bound u hi
  have hw : width u.rank (bits (u.matrix i)) ≤ width (16*input u) (matrixBits (input u) (16*input u)) := by
    have he := hb.trans (show matrixBits (input u) u.rank ≤ matrixBits (input u) (16*input u) by
      unfold matrixBits; gcongr)
    unfold width minorExp rowExp beta; gcongr
  unfold word
  apply Nat.mul_le_mul_left
  omega

theorem integer_word (d : ℕ) (hd : d ≤ 16*input u) :
    d + (d + valExp (input u) d) + 1 ≤ word (input u) := by
  let L := input u
  have h : d + (d + valExp (input u) d) + 1 ≤ (20*L + 4*d + 16)*(d+1) := by
    unfold valExp L
    nlinarith [Nat.zero_le (d^2),Nat.zero_le (input u*d)]
  refine h.trans ?_
  have z : (20*L+4*d+16)*(d+1) ≤ (20*L+4*(16*L)+16)*(16*L+1) := by
    change d ≤ 16*L at hd
    gcongr
  apply z.trans
  unfold word
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^16))
  unfold L; omega

theorem all_differences_fit {i x j} (hi : i < u.K) (hx : x < 2^u.B.size) (hj : j < u.rank)
    (s : Finset ℕ) (hs : s ⊆ range (j+1)) :
    (∑ k ∈ s, ((-1 : ℤ) ^ (j-k) * j.choose k) *
      u.test (u.vector reducer i) i (x+k)).natAbs.size ≤ word (input u) :=
  (diff_register u hi hx hj s hs).bits.trans (integer_word u _ (rank_le u))

theorem euclid_word {a b j x y : ℕ} {s t v w : ℤ} (ha : a.size ≤ input u)
    (hb : b.size ≤ input u) (h : EGState a b j x y s t v w) :
    ∀ z ∈ [s,t,v,w], z.natAbs.size ≤ word (input u) := by
  intro z hz
  have h1 := (eg_bits ha hb h).2.2.2 z hz
  apply ((Nat.size_le_size h1).trans Nat.size_pow.le).trans
  unfold word
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^16))
  have h2 := Nat.mul_le_mul_right (input u+1) (Nat.le_add_right (2*input u) 2)
  omega

theorem product_mag {n : ℕ} (a : List ℤ) (ha : ∀ z ∈ a, Mag n z) :
    Mag (n*a.length) a.prod := by
  induction a with
  | nil => simp [Mag]
  | cons z a ih =>
    rw [List.length_cons,Nat.mul_succ,add_comm,List.prod_cons]
    exact (ha z (.head _)).mul (ih fun x hx => ha x (.tail z hx))

/-- All partial products of the six matrix powers and a binomial coefficient,
even when the final entry is zero. -/
def cellFactors (i : ℕ) (j k : Fin u.rank) : List ℤ :=
  [(u.N:ℤ)^(u.rank/2-j.val), (u.R:ℤ)^(u.rank-j.val), (u.M:ℤ)^(u.k-j.val),
    (u.s:ℤ)^(u.rank-1-j.val), (u.B:ℤ)^k.val,
    ((u.center i:ℤ) - u.s*(u.c:ℤ))^(j.val-k.val), j.val.choose k.val]

theorem cell_registers {i} (hi : i < u.K) (j k : Fin u.rank) {a : List ℤ}
    (hp : a <+: cellFactors u i j k) : a.prod.natAbs.size ≤ word (input u) := by
  obtain ⟨hN,hR,hM,hB,hs,_⟩ := public_magnitudes u
  have hk := u.k_le
  have hr := rank_le u
  let L := input u
  have le : L ≤ 2*L+1 := by omega
  have h : ∀ z ∈ a, Mag ((2*L+1)*u.rank) z := by
    intro z hz
    have e := hp.subset hz
    simp only [cellFactors,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hN.mono le).pow (by omega)
    · exact (hR.mono le).pow (by omega)
    · exact (hM.mono le).pow (by omega)
    · exact (hs.mono le).pow (by omega)
    · exact (hB.mono le).pow k.isLt.le
    · exact (shift_mag u hi).pow (by omega)
    · exact (Mag.nat (Nat.choose_le_two_pow _ _)).mono
        (j.isLt.le.trans (Nat.le_mul_of_pos_left _ (by omega)))
  apply (product_mag a h).bits.trans
  have hl : a.length ≤ 7 := hp.length_le
  have f : (2*L+1)*u.rank*a.length ≤ (2*L+1)*(16*L)*7 := by
    change u.rank ≤ 16*L at hr; gcongr
  apply (Nat.add_le_add_right f 1).trans
  unfold word
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^16))
  unfold L
  nlinarith [Nat.zero_le (input u ^ 2)]

/-- Certification of the actual LLL run in each window, including arithmetic
at *every* pass and sweep prefix, independent of the recovery promise. -/
theorem window_trace {i} (hi : i < u.K) :
    let A := u.matrix i
    InitTiles A (word (input u)) ∧
    Trace (word (input u)) (fuel u.rank (bits A)) (init (gram A),1) ∧
    (reduce A).2 ≤ fuel u.rank (bits A)*(u.rank+1) := by
  apply full_trace _ (table_word u hi)
  rw [u.matrix_det]; exact_mod_cast u.volume_pos.ne'

def execute (u : Public) : ℕ × ℕ :=
  let p := prepare u
  let a := scan u p.1 u.K
  (a.1, (p.2+a.2)*unitCost (word (input u)))

def polynomial (L : ℕ) := (prepOps L + 1 + perWindow L) * unitCost (word L)

/-- Check that all naming layers of the budget expand to an ordinary
polynomial with natural coefficients, not (for instance) `2^L`. -/
def Poly (f : ℕ → ℕ) := ∃ P : Polynomial ℕ, ∀ n, P.eval n = f n

private lemma pc (a : ℕ) : Poly (fun _ => a) := ⟨Polynomial.C a, by simp⟩
private lemma px : Poly (fun n => n) := ⟨Polynomial.X, by simp⟩
private lemma pa {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun n => by rw [Polynomial.eval_add,hp,hq]⟩
private lemma pm {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun n => by rw [Polynomial.eval_mul,hp,hq]⟩
private lemma pp {f} {k : ℕ} (hf : Poly f) : Poly (fun n => f n ^ k) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^k, fun n => by rw [Polynomial.eval_pow,hp]⟩

private lemma pe : Poly (fun n => evalOps (16*n)) := by
  unfold evalOps
  repeat' first | exact px | exact pc _ | apply pa | apply pm

private lemma pl : Poly (fun n => levelOps (16*n)) := by
  unfold levelOps liveOps diffOps
  repeat' first | exact pe | exact px | exact pc _ | apply pa | apply pm

private lemma pf : Poly (fun n => fuel (16*n) (matrixBits n (16*n))) := by
  unfold fuel beta matrixBits
  repeat' first | exact px | exact pc _ | apply pa | apply pm

private lemma pw : Poly word := by
  unfold word width rowExp minorExp beta matrixBits
  repeat' first | exact px | exact pc _ | apply pa | apply pm

private lemma pper : Poly perWindow := by
  have d := pm (pc 16) px
  have one := pc 1
  have b : Poly (fun L => buildOps (16*L)) := by
    unfold buildOps
    repeat' first | exact px | exact pc _ | apply pa | apply pm
  have reduction : Poly (fun L => latticeOps (16*L) (matrixBits L (16*L))) := by
    exact pa (pa (pm (pa (pm d d) d) (pa (pm (pc 8) d) (pc 4)))
      (pm (pm (pc 64) (pp (k:=2) (pa d one))) (pa (pa d (pc 4)) (pm pf (pa d one)))))
      (pm (pa pf one) (pa (pm (pc 16) d) (pc 32)))
  exact pa (pa (pa (pa (pa b reduction) (pa one (pm px pl)))
    (pa one (pm (pp (k:=2) d) (pa pe (pc 10))))) (pc 12)) (pc 4)

theorem polynomial_eval : ∃ P : Polynomial ℕ, ∀ L, P.eval L = polynomial L := by
  have prep : Poly prepOps := by
    unfold prepOps
    repeat' first | exact px | exact pc _ | apply pa | apply pm
  exact pm (pa (pa prep (pc 1)) pper) (pm (pc (2^20)) (pp (k:=3) (pa pw (pc 1))))

theorem execute_spec : (execute u).1 = u.factorWith reducer ∧
    (execute u).2 ≤ u.K * polynomial (input u) := by
  obtain ⟨p,cp⟩ := prepare_spec u
  obtain ⟨a,ca⟩ := scan_spec u (le_refl _)
  change (prepare u).1 = canonical u at p
  simp only [execute, p]
  constructor
  · rw [a,Public.factorWith,Public.recoverWith,Public.candidates]
    congr 1
    ext x
    simp only [mem_filter,mem_biUnion,hits]
    constructor
    · rintro ⟨i,hi,hx,h⟩; exact ⟨⟨i,hi,hx⟩,h⟩
    · rintro ⟨⟨i,hi,hx⟩,h⟩; exact ⟨i,hi,hx,h⟩
  · rw [polynomial, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have h := Nat.le_mul_of_pos_left (prepOps (input u)+1) u.hk
    rw [mul_add u.K]; omega

theorem factor_spec (h : ∃ p, u.Good p) :
    1 < (execute u).1 ∧ (execute u).1 < u.N ∧ (execute u).1 ∣ u.N ∧
      (execute u).2 ≤ u.K * polynomial (input u) := by
  obtain ⟨a,b,c⟩ := u.factor_spec reducer h
  rw [(execute_spec u).1]; exact ⟨a,b,c,(execute_spec u).2⟩

theorem noisy_factor {p : ℕ} (hp : 1 < p) (hlt : p < u.N) (hd : p ∣ u.N)
    (hl : u.N ≤ (2*p)^2) (hu : p^2 ≤ u.N) (ha : p ≡ u.a [MOD u.R])
    (hh : (u.M : ℝ) ^ (u.α : ℝ) ≤ u.hit p)
    (hs : (u.N : ℝ) ^ (1/4 : ℝ) ≤ (u.K : ℝ)*u.R*(u.M : ℝ)^((u.α : ℝ)^2)) :
    1 < (execute u).1 ∧ (execute u).1 < u.N ∧ (execute u).1 ∣ u.N ∧
      (execute u).2 ≤ u.K * polynomial (input u) :=
  factor_spec u ⟨p,hp,hlt,hd,hl,Nat.le_sqrt'.mpr hu,ha,u.noisy_credit hh hs⟩

/-- One uniform polynomial for all public instances, including unsuccessful
inputs. The explicit multiplier is the *value* of K, not its binary length. -/
theorem complete :
    ∃ P : Polynomial ℕ, ∀ u : Public,
      (execute u).2 ≤ u.K * P.eval (input u) ∧
      (execute u).1 = u.factorWith reducer ∧
      (∀ i < u.K, let A := u.matrix i;
        InitTiles A (word (input u)) ∧
        Trace (word (input u)) (fuel u.rank (bits A)) (init (gram A),1) ∧
        (reduce A).2 ≤ fuel u.rank (bits A)*(u.rank+1)) ∧
      ((∃ p, u.Good p) → 1 < (execute u).1 ∧ (execute u).1 < u.N ∧ (execute u).1 ∣ u.N) := by
  obtain ⟨P,hP⟩ := polynomial_eval
  refine ⟨P, fun u => ?_⟩
  rw [hP]
  exact ⟨(execute_spec u).2,(execute_spec u).1,fun _ hi => window_trace u hi,
    fun h => by rw [(execute_spec u).1]; exact u.factor_spec reducer h⟩

end NoisyRecovery.Runtime

#print axioms NoisyRecovery.Runtime.cell_registers
#print axioms NoisyRecovery.Runtime.all_differences_fit
#print axioms NoisyRecovery.Runtime.euclid_word
#print axioms NoisyRecovery.Runtime.window_trace
#print axioms NoisyRecovery.Runtime.lattice_spec
#print axioms NoisyRecovery.Runtime.window_spec
#print axioms NoisyRecovery.Runtime.polynomial_eval
#print axioms NoisyRecovery.Runtime.execute_spec
#print axioms NoisyRecovery.Runtime.factor_spec
#print axioms NoisyRecovery.Runtime.noisy_factor
#print axioms NoisyRecovery.Runtime.complete
