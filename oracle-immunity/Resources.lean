module
public import Space
public import Estimates

@[expose] public section
namespace Oracle.PH
open Word

namespace Seed
open Polynomial
noncomputable section

theorem candidate_complete (u : ℕ) (p : (ZMod 2)[X]) (hp : p.natDegree ≤ u) :
    ∃ n < 2^(u+1), candidate u n = p := by
  let q : degreeLT (ZMod 2) (u+1) := ⟨p,mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
  let i := polyIndex u q
  refine ⟨i.val,i.isLt,?_⟩
  simp only [candidate,Nat.mod_eq_of_lt i.isLt,Fin.eta]
  exact congrArg Subtype.val ((polyIndex u).symm_apply_apply q)

/-- A bounded double loop through binary polynomial encodings tests
irreducibility. Only two factors and their product need be live. -/
def trial (u : ℕ) (p : (ZMod 2)[X]) :=
  gate false (fun i => gate false (fun j => decide
    (p = candidate u i * candidate u j → (candidate u i).degree = 0 ∨
      (candidate u j).degree = 0)) (2^(u+1))) (2^(u+1))

theorem all_gate (f : ℕ → Bool) (n : ℕ) : gate false f n = true ↔ ∀ i < n, f i = true := by
  have h := gate_or (fun i => !(f i)) n
  rw [show gate true (fun i => !(f i)) n = !(gate false f n) from gate_dual false f n] at h
  simpa using (not_congr h)

theorem trial_spec {u : ℕ} {p : (ZMod 2)[X]} (hu : 0 < u) (hm : p.Monic)
    (hd : p.natDegree = u) : trial u p = true ↔ Irreducible p := by
  simp only [trial,all_gate,decide_eq_true_eq,irreducible_iff,isUnit_iff_degree_eq_zero]
  constructor
  · intro h
    refine ⟨?_,fun a b he => ?_⟩
    · rw [degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast hu.ne'
    · have ha := natDegree_le_of_dvd (show a ∣ p from ⟨b,he⟩) hm.ne_zero
      have hb := natDegree_le_of_dvd (show b ∣ p from ⟨a,he.trans (mul_comm ..)⟩) hm.ne_zero
      obtain ⟨i,hi,rfl⟩ := candidate_complete u a (ha.trans_eq hd)
      obtain ⟨j,hj,rfl⟩ := candidate_complete u b (hb.trans_eq hd)
      exact h i hi j hj he
  · exact fun h i _ j _ he => h.2 he

def passes (u n : ℕ) : Bool :=
  let p := candidate u n
  decide (p.leadingCoeff = 1 ∧ p.natDegree = u) && trial u p

theorem passes_spec {u n : ℕ} (hu : u ≠ 0) (hn : n < 2^(u+1)) : passes u n = true ↔ Good u n := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm,hd⟩,ht⟩
    exact ⟨hn,hm,hd,(trial_spec (Nat.pos_of_ne_zero hu) hm hd).mp ht⟩
  · rintro ⟨_,hm,hd,hi⟩
    exact ⟨⟨hm,hd⟩,(trial_spec (Nat.pos_of_ne_zero hu) hm hd).mpr hi⟩

theorem first_bounded (u : ℕ) (hu : u ≠ 0) :
    first u hu < 2^(u+1) ∧ passes u (first u hu) = true ∧
      ∀ n < first u hu, passes u n = false := by
  classical
  have h := first_spec u hu
  refine ⟨h.1,(passes_spec hu h.1).mpr h,fun n hn => Bool.eq_false_iff.mpr (fun he => ?_)⟩
  exact (Nat.find_min (has_modulus u hu) hn) ((passes_spec hu (hn.trans h.1)).mp he)

/-- Field coordinates in the basis used by the source are exactly the
coefficients of a reduced polynomial, not arbitrary lookup tables. -/
theorem quotient_coordinates {p : (ZMod 2)[X]} (hm : p.Monic) (f : (ZMod 2)[X])
    (i : Fin p.natDegree) :
    (AdjoinRoot.powerBasisAux' hm).repr (AdjoinRoot.mk p f) i = (f %ₘ p).coeff i := by
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.modByMonicHom_mk]

end
end Seed

/-- Descending seed enumeration in tail position. -/
def scanCount (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i+1, acc => scanCount f i (acc + if f i then 1 else 0)

theorem scan_eq (f : ℕ → Bool) (n acc : ℕ) : scanCount f n acc = count f n + acc := by
  induction n generalizing acc with
  | zero => simp [count,scanCount]
  | succ n ih => rw [scanCount,ih,count]; omega

theorem scan_invariant (f : ℕ → Bool) {n i acc : ℕ} (h : i+acc ≤ n) :
    scanCount f i acc ≤ n := by rw [scan_eq]; exact (Nat.add_le_add_right (count_bound ..) _).trans h

/-- Oracle access for one seed. Only a tape function is passed to the
verifier: the suffix of length 2^u - 1 - len w is never materialized. -/
def fresh (G : Source) (j : ℕ) (w : Word) (seed : ℕ) : Tape :=
  fill w (calendar.atTime (j+1)-len w) (fun q => G j seed (q+len w))

def play (a : Account) (j : ℕ) (A : Tape) (sign : Bool) :=
  if active a j then selector a j A && (if sign then target a j A else !(target a j A))
  else false

def forecast (G : Source) : Desk := fun i j w =>
  let total := 2^seedBits j
  let rate := fun sign => (scanCount (fun seed => play (decode i) j (fresh G j w seed) sign)
    total 0 : ℚ) / 2^seedBits j
  (rate true - rate false)/4

theorem play_eq (G : Source) (i j : ℕ) (w : Word) (seed : ℕ) (sign : Bool) :
    play (decode i) j (fresh G j w seed) sign =
      let v := sample G j w seed
      (tests i j).select v && (if sign then (tests i j).target v else !(tests i j).target v) := by
  have he : fresh G j w seed = readBit (sample G j w seed) := (read_extend ..).symm
  by_cases h : active (decode i) j <;> simp [play,he,tests,h]

theorem forecast_eq (G : Source) : forecast G = desk (seeds G tests) := by
  funext i j w
  simp only [forecast,play_eq,scan_eq,Nat.add_zero,ite_true,Bool.false_eq_true,ite_false,
    desk,seeds,Trial.forecast,Trial.rate]

/-- Stages, accounts and factor reconstructions are bounded loops in the
input length. Check the capped calendar before computing the full stage. -/
def pricedBook (G : Source) (w : Word) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 =>
    let previous := pricedBook G w i j
    if opened (len w) j then previous * (market calendar (delay (forecast G) i) j).factor w
    else previous

def pricedPool (G : Source) (w : Word) : ℕ → ℚ
  | 0 => 1
  | i+1 => pricedPool G w i - reserve (i+1) + reserve (i+1)*pricedBook G w i (len w)

def evaluate (G : Source) (w : Word) := pricedPool G w (len w)

theorem pricedBook_eq (G : Source) (w : Word) (i j : ℕ) :
    pricedBook G w i j = book calendar (delay (forecast G) i) j w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pricedBook,book,ih]
    split
    · rfl
    · next h =>
      have he := le_of_not_gt (mt (opened_spec _ _).mpr h)
      rw [Stage.idle _ w he,mul_one]

theorem pricedPool_eq (G : Source) (w : Word) (i : ℕ) :
    pricedPool G w i = pool calendar (forecast G) i w := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pricedPool,ih,pricedBook_eq,pool,cash]

theorem evaluate_eq (G : Source) : evaluate G = capital G := by
  funext w
  rw [evaluate,pricedPool_eq,forecast_eq]; rfl

/-- Dyadic input and output register sizes. -/
def places (n : ℕ) := n*width n+n

theorem output (G : Source) (w : Word) : ∃ z : ℕ,
    z ≤ 2^(len w + places (len w)) ∧ evaluate G w = z / (2:ℚ)^places (len w) := by
  rw [evaluate_eq]
  obtain ⟨z,hz⟩ := mixture_grid calendar _ (desk_fits (seeds G tests) (fun _ _ => le_rfl)) w
  change capital G w * 2^places (len w) = (z:ℚ) at hz
  have hp : 0 < capital G w := mixture_pos ..
  have hn : (0:ℚ) ≤ z := hz ▸ (by positivity : 0 ≤ capital G w * 2^places (len w))
  have hn' : 0 ≤ z := by exact_mod_cast hn
  have he : (z.toNat:ℚ) = (z:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn'
  refine ⟨z.toNat,?_,(eq_div_iff (by positivity)).mpr (hz.trans he.symm)⟩
  have hu : capital G w ≤ 2^len w := mixture_upper ..
  have h : (z.toNat:ℚ) ≤ (2:ℚ)^(len w + places (len w)) := by
    rw [he,← hz,pow_add]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  exact_mod_cast h

/-- Quantities actually used for a reached stage. In particular, the
clock may be too big to run; its *binary length* is nevertheless small. -/
theorem live {w : Word} {i j : ℕ} (hi : i < len w) (hj : opened (len w) j = true) :
    let n := len w
    let a := decode i
    let p := clock a.machine (tally j)
    let u := tally (j+1)
    a.k ≤ n ∧ a.machine.code ≤ n ∧ p ≤ 2^((n+2)*n) ∧
    u ≤ n ∧ seedBits j ≤ n^2 ∧
    (active a j → p < n ∧ a.k*p ≤ n^2) ∧
    (∀ f, count f (2^seedBits j) ≤ 2^(n^2)) ∧
    (∀ r ≤ 256*n, (logSum r).1 ≤ 2^((256*n)*(256*n+1)) ∧
      (logSum r).2 ≤ 2^((256*n)*(256*n+1))) := by
  obtain ⟨ht,hu,_,hs⟩ := open_size ((opened_spec _ _).mp hj)
  obtain ⟨hk,he,hc⟩ := decode_size i
  have hk' : (decode i).k ≤ len w := hk.trans_lt hi
  refine ⟨hk',hc.trans hi.le,?_,hu,hs,?_,fun f => ?_,fun r hr => ?_⟩
  · rw [pow_mul]
    have hb : tally j+2 ≤ 2^(len w+2) := (show tally j+2 ≤ len w+2 by omega).trans Nat.lt_two_pow_self.le
    exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (he.trans_lt hi))
  · intro ha
    have hp := lt_of_lt_of_le ha hu
    exact ⟨hp,by rw [pow_two]; exact Nat.mul_le_mul hk' hp.le⟩
  · exact (count_bound ..).trans (Nat.pow_le_pow_right (by decide) hs)
  · have hb := (sum_sizes r).2.2.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul hr (Nat.succ_le_succ hr)))
    exact ⟨(sum_num_bound r).trans hb,hb⟩

noncomputable def single : Price := evaluate Seed.source

theorem martingale : single empty = 1 ∧ Fair single ∧
    ∀ w, 0 < single w ∧ single w ≤ 2^len w ∧ Grid (places (len w)) (single w) := by
  rw [single,evaluate_eq]
  exact ⟨rfl,mixture_fair calendar (desk (seeds Seed.source tests)),fun w =>
    ⟨mixture_pos ..,mixture_upper ..,
      mixture_grid _ _ (desk_fits (seeds Seed.source tests) (fun _ _ => le_rfl)) w⟩⟩

/-- Explicit dependency boundary: the two general circuit estimates are
not supplied by Mathlib. In particular, this is not an unconditional
formalization of the average-case depth hierarchy theorem. -/
theorem relativizedImmunity (H : OppositeRootBound) (B : BoundedIndependenceBound) :
    ∀ A, ¬ Wins single A → (∀ k, 1 ≤ k → Dual A k) ∧
      (∀ k, 1 ≤ k → level A k true ≠ level A k false) ∧ ¬ collapse A := by
  intro A h
  rw [single,evaluate_eq] at h
  have dual := dual_of_sound Seed.source (sound_reduction H B) A h
  exact ⟨dual,separation dual⟩

theorem collapse_success (H : OppositeRootBound) (B : BoundedIndependenceBound) (A : Tape)
    (h : collapse A ∨ level A 1 true = level A 1 false) : Wins single A := by
  by_contra hl
  obtain ⟨_,sep,hc⟩ := relativizedImmunity H B A hl
  exact h.elim hc (sep 1 le_rfl)

#print axioms Seed.first_bounded
#print axioms evaluate_eq
#print axioms output
#print axioms live
#print axioms martingale
#print axioms relativizedImmunity
#print axioms collapse_success
end Oracle.PH
