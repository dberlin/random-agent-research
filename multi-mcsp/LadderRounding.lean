module

public import DepthCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Theorem 12, single-output budgets. The count is for the actual accepting
words, not for an auxiliary promise on the cardinality of the yes set. -/

@[expose] public section
noncomputable section
namespace Multi.LadderRounding
open Classical Finset Filter Asymptotics Multi.ParityEdges Multi.QueryTail
open Multi.LadderConsequences Multi.DepthLadder Multi.TwistedLadder
open Multi.UnorderedGraphTest (fits_mono)

/-- A fixed threshold costs no output rows. Otherwise the last `v` rows
are the binary digits of the threshold, least significant first. -/
inductive Budget : ℕ → Type where
  | fixed (k : ℕ) : Budget 0
  | binary (v : ℕ) : Budget v

def Budget.read : {v : ℕ} → Budget v → (Fin v → Bool) → ℕ
  | _, .fixed k, _ => k
  | _, .binary v, bits => ∑ i : Fin v, if bits i then 2^i.val else 0

variable {Ω : Type*} {b p u v s t : ℕ}

/-- Seeds, maps, and even the choice of a fixed threshold may depend on the
input length. No correctness condition is imposed at any seed. -/
structure Trial (Ω : Type*) (b u v : ℕ) where
  seeds : Finset Ω
  weight : Ω → ℝ
  nonneg : ∀ z ∈ seeds, 0 ≤ weight z
  total : ∑ z ∈ seeds, weight z = 1
  out : Ω → Cube b → Answer u v
  mode : Ω → Budget v

namespace Trial

variable (T : Trial Ω b u v)

def budget (z : Ω) (x : Cube b) := (T.mode z).read (T.out z x).2

def worst := T.seeds.sup fun z => univ.sup fun x => T.budget z x

theorem budget_le_worst {z : Ω} (hz : z ∈ T.seeds) (x : Cube b) :
    T.budget z x ≤ T.worst :=
  le_trans (Finset.le_sup (f := T.budget z) (mem_univ x))
    (Finset.le_sup (f := fun w => univ.sup (T.budget w)) hz)

def success : ℝ := ∑ z ∈ T.seeds, T.weight z * switchSuccessProb
  (univ.filter fun x => Fits {(T.out z x).1} (T.budget z x))

/-- Each row has its own adaptive tree, including every emitted budget bit.
The full list equality also determines the number of rows. -/
def Computes (hu : 1 ≤ u) (p : ℕ) : Prop :=
  ∃ ts : Ω → List (QueryTree b p), ∀ z ∈ T.seeds, ∀ x,
    (ts z).map (fun q => evalTree q x) = encodeScalarOutput hu v (T.out z x)

theorem computes_of_edge {P : Params} {T : Trial Ω P.b u v} (hu : 1 ≤ u)
    (ts : Ω → List (EdgeORTree P p)) (h : ∀ z ∈ T.seeds, ∀ x,
      (ts z).map (fun q => evalEdgeORTree P q x) = encodeScalarOutput hu v (T.out z x)) :
    T.Computes hu p := by
  refine ⟨fun z => (ts z).map (compileEdgeORTree P), ?_⟩
  intro z hz x
  simpa only [List.map_map, Function.comp_def, evalTree_compileEdgeORTree] using h z hz x

private def yes (hu : 1 ≤ u) (z : Ω) : Finset (List Bool) :=
  (univ.filter fun x => Fits {(T.out z x).1} (T.budget z x)).image
    (fun x => encodeScalarOutput hu v (T.out z x))

private theorem yes_iff (hu : 1 ≤ u) (z : Ω) (x : Cube b) :
    encodeScalarOutput hu v (T.out z x) ∈ T.yes hu z ↔
      Fits {(T.out z x).1} (T.budget z x) := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hx
    have eq := encodeScalarOutput_injective hu v he
    unfold budget
    rw [← eq]
    exact (mem_filter.mp hy).2
  · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, h⟩)

/-- The only size input for acceptance is a bound on the emitted integers.
Even an empty yes image is allowed. -/
theorem randomized_count (hp : 1 ≤ p) (hpb : p ≤ b) (hu : 1 ≤ u)
    (trees : T.Computes hu p) (low : T.worst ≤ s)
    {K M : ℕ} (hK : 1 ≤ K) (count : smallCount u v s ≤ K) (rows : 2^u + v ≤ M) :
    T.success ≤ 1/2 + (16*p*Real.logb 2 (2*K*b/p) + 9*p + 8*Real.logb 2 M) / (2*b) := by
  obtain ⟨ts, eval⟩ := trees
  have pos : 1 ≤ 2^u + v := (Nat.one_le_pow u 2 (by decide)).trans (Nat.le_add_right _ _)
  have len (z) (hz : z ∈ T.seeds) : (ts z).length = 2^u + v := by
    have h := congrArg List.length (eval z hz (fun _ => false))
    rwa [List.length_map, encodeScalarOutput_length] at h
  have card (z) (hz : z ∈ T.seeds) : (T.yes hu z).card ≤ K := by
    refine le_trans (small_encoded_output_count u v s hu _ ?_) count
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨T.out z x, fits_mono (mem_filter.mp hx).2 ((T.budget_le_worst hz x).trans low), rfl⟩
  have bound := adaptive_randomized_advantage (hp.trans hpb) p hp hpb T.seeds T.weight
    T.nonneg T.total K M hK (pos.trans rows) ts (T.yes hu)
    (fun z hz => List.length_pos_iff.mp (by rw [len z hz]; exact pos))
    (fun z hz => (len z hz).le.trans rows) card
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro z hz
  congr 2
  ext x
  simp only [accepted, mem_filter, output_compileTree, eval z hz, yes_iff]

end Trial

private theorem row_bound (ut : u ≤ t) (vt : v ≤ t) : 2^u + v ≤ 2^(t+1) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) ut
  have := Nat.lt_two_pow_self (n := t)
  rw [pow_succ]
  omega

private theorem log_bound {a : ℝ} {m : ℕ} (ha : 0 < a) (hm : a ≤ 2^m) :
    Real.logb 2 a ≤ m := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ha hm
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h

private theorem simplify_error {p b t s : ℝ} (hp : 1 ≤ p) (hb : 0 < b) (ht : 2 ≤ t)
    (hs : 0 ≤ s) {a m : ℝ} (ha : a ≤ 1 + 4*t*(s+1) + t) (hm : m ≤ t+1) :
    (16*p*a + 9*p + 8*m) / (2*b) ≤ 64 * (p*t*(s+1)/b) := by
  have pt : p ≤ p*t := by nlinarith
  have pt' : t ≤ p*t := by nlinarith
  have h : p*t ≤ p*t*(s+1) := by nlinarith [mul_nonneg (show 0 ≤ p*t by positivity) hs]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hb]
  calc
    _ ≤ (128 * (p*t*(s+1))) * b := by
      apply mul_le_mul_of_nonneg_right _ hb.le
      linarith only [hp, pt, pt', h, hm, mul_le_mul_of_nonneg_left ha (show 0 ≤ p by linarith)]
    _ = _ := by ring

/-- A dyadic size band gives an explicit loss, including the `+1` needed
when `s = 0`. There is no depth-circuit parity estimate in this argument. -/
theorem randomized_band (T : Trial Ω b u v) (hp : 1 ≤ p) (hpb : p ≤ b)
    (hu : 1 ≤ u) (trees : T.Computes hu p) (low : T.worst ≤ s)
    (ht : 2 ≤ t) (ut : u ≤ t) (vt : v ≤ t) (bt : b ≤ 2^t) (st : s < 2^t) :
    T.success ≤ 1/2 + 64 * ((p:ℝ)*t*((s:ℝ)+1)/b) := by
  let k := 4*t*(s+1)
  have card : smallCount u v s ≤ 2^k := (Nat.le_add_right _ _).trans (count_envelope ht hu ut vt st)
  refine (T.randomized_count hp hpb hu trees low (Nat.one_le_pow k 2 (by decide)) card
    (row_bound ut vt)).trans (add_le_add le_rfl ?_)
  have hp' : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (hp.trans hpb)
  have arg : (2:ℝ)*↑(2^k : ℕ)*b/p ≤ 2^(1+k+t) := by
    refine (div_le_self (by positivity) hp').trans ?_
    rw [pow_add, pow_add, pow_one, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bt) (by positivity)
  have a := log_bound (by positivity) arg
  have m := log_bound (a := (↑(2^(t+1) : ℕ) : ℝ)) (m := t+1) (by positivity) (by simp)
  unfold k at a
  push_cast at a m ⊢
  exact simplify_error hp' hb (by exact_mod_cast ht) (Nat.cast_nonneg s) a m

/-- Convert a common `O(log₂ n)` constant into an integer band. This
simultaneously bounds the switch count and proves polynomial output length. -/
theorem width_rounding {n C : ℕ} (hC : 2 ≤ C) (hn : C ≤ n)
    (hb : b ≤ C*n) (hu : (u:ℝ) ≤ C * Real.logb 2 n) (hv : (v:ℝ) ≤ C * Real.logb 2 n) :
    let t := ⌈(C:ℝ) * Real.logb 2 n⌉₊
    2 ≤ t ∧ u ≤ t ∧ v ≤ t ∧ b ≤ 2^t ∧ (t:ℝ) ≤ (C+1:ℝ) * Real.logb 2 n ∧
      2^u + v ≤ 4 * n^C := by
  intro t
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hC.trans hn
  have np : (0:ℝ) < n := by linarith
  have l1 : 1 ≤ Real.logb 2 n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) n2
    rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  have lo : (C:ℝ)*Real.logb 2 n ≤ t := Nat.le_ceil _
  have hi : (t:ℝ) ≤ (C:ℝ)*Real.logb 2 n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have gt : (2:ℝ) ≤ t := le_trans (by nlinarith [show (2:ℝ) ≤ C by exact_mod_cast hC]) lo
  have ut := Nat.cast_le.mp (hu.trans lo)
  have vt := Nat.cast_le.mp (hv.trans lo)
  have eq : (2:ℝ)^((C:ℝ)*Real.logb 2 n) = (n:ℝ)^C := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) np,
      Real.rpow_natCast]
  refine ⟨by exact_mod_cast gt, ut, vt, ?_, by linarith, (row_bound ut vt).trans ?_⟩
  · have pow : b ≤ n^C := calc
      b ≤ C*n := hb
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
      _ ≤ n^C := Nat.pow_le_pow_right (by omega) hC
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) lo
    rw [eq, Real.rpow_natCast] at h
    exact pow.trans (by exact_mod_cast h)
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hi
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), eq, Real.rpow_one] at h
    have h' : (2:ℝ)^(t+1) ≤ 4 * (n:ℝ)^C := by rw [pow_succ]; linarith
    exact_mod_cast h'

/-- The power gap pays for a whole extra gate, uniformly over `p`. -/
private theorem query_overhead {ι : Type*} {l : Filter ι} {n b p : ι → ℕ}
    (hn : Tendsto n l atTop) {ε c η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hη : 0 < η)
    (hb : ∀ᶠ i in l, c * (n i:ℝ) ≤ b i)
    (hp : ∀ᶠ i in l, (p i:ℝ) ≤ (n i:ℝ)^(1-ε)) :
    ∀ᶠ i in l, (p i:ℝ)*Real.logb 2 (n i) ≤ η * b i := by
  have ht : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hl : (fun i => Real.logb 2 (n i)) =o[l] (fun i => (n i:ℝ)^ε) := by
    simpa only [Real.logb, Function.comp_def, div_eq_inv_mul] using
      ((isLittleO_log_rpow_atTop hε).comp_tendsto ht).const_mul_left (Real.log 2)⁻¹
  filter_upwards [ht.eventually_gt_atTop 0, hb, hp, hl.bound (mul_pos hη hc)] with i ni bi pi hi
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hi
  calc
    _ ≤ (p i:ℝ)*(η*c*(n i:ℝ)^ε) := mul_le_mul_of_nonneg_left
      ((Real.le_norm_self _).trans hi) (Nat.cast_nonneg _)
    _ ≤ (n i:ℝ)^(1-ε)*(η*c*(n i:ℝ)^ε) := mul_le_mul_of_nonneg_right pi (by positivity)
    _ = η*(c*(n i:ℝ)) := by
      rw [← mul_assoc, mul_comm _ (η*c), mul_assoc, ← Real.rpow_add ni, sub_add_cancel,
        Real.rpow_one, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left bi hη.le

/-- The integer threshold used for a prescribed error. The floor is taken
only after division by the actual `p log₂ n`, not by its power upper bound. -/
def cutoff (η : ℝ) (b p n : ℕ) := ⌊η * ((b:ℝ) / (p * Real.logb 2 n))⌋₊

private theorem budget_rounding {η L C : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2)
    (hp : 1 ≤ p) (hL : 1 ≤ L) (ht : (t:ℝ) ≤ (C+1)*L) (hC : 0 ≤ C)
    (overhead : (p:ℝ)*L ≤ η*b) (hs : (s:ℝ) ≤ η * ((b:ℝ)/(p*L))) :
    p ≤ b ∧ s < b ∧ 64 * ((p:ℝ)*t*((s:ℝ)+1)/b) ≤ 128*(C+1)*η := by
  have pr : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have pl : (p:ℝ) ≤ p*L := le_mul_of_one_le_right (by positivity) hL
  have p1 := pr.trans pl
  have pb : (p:ℝ) ≤ b := (pl.trans overhead).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) b])
  have br : (0:ℝ) < b := by linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hs
  have sb : (s:ℝ) < b := calc
    _ ≤ (s:ℝ)*(p*L) := le_mul_of_one_le_right (by positivity) p1
    _ ≤ η*b := hs
    _ < _ := by nlinarith
  refine ⟨Nat.cast_le.mp pb, Nat.cast_lt.mp sb, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ br]
  calc
    _ ≤ 64 * ((p:ℝ)*((C+1)*L)*((s:ℝ)+1)) := by gcongr
    _ = 64 * (C+1) * ((s:ℝ)*(p*L)+p*L) := by ring
    _ ≤ 64 * (C+1) * (η*b + η*b) := mul_le_mul_of_nonneg_left (add_le_add hs overhead)
      (by positivity)
    _ = _ := by ring

/-- Theorem 12, randomized small budgets, in epsilon form. Both `C` bounds
can be enlarged to one common integer constant. The hypotheses are uniform
only over the seeds at the current length; their space and weights may vary.
The conclusion exhibits the integer cutoff and bounds *every* supplied
budget by it, as well as bounding the actual success probability. -/
theorem randomized_small_budgets {ι : Type*} {l : Filter ι} {n b p u v : ι → ℕ}
    {Ω : ι → Type*} (T : ∀ i, Trial (Ω i) (b i) (u i) (v i))
    (hn : Tendsto n l atTop) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {C : ℕ} (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * (n i:ℝ) ≤ b i ∧ b i ≤ C * n i)
    (queries : ∀ᶠ i in l, 1 ≤ p i ∧ (p i:ℝ) ≤ (n i:ℝ)^(1-ε))
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (n i) ∧ (v i:ℝ) ≤ C * Real.logb 2 (n i))
    (trees : ∀ᶠ i in l, ∃ hu : 1 ≤ u i, (T i).Computes hu (p i))
    (low : (fun i => ((T i).worst:ℝ)) =o[l]
      (fun i => (b i:ℝ) / (p i * Real.logb 2 (n i))))
    {δ : ℝ} (hδ : 0 < δ) :
    let η := min (1/2) (δ / (128 * ((C:ℝ)+1)))
    ∀ᶠ i in l, (∀ z ∈ (T i).seeds, ∀ x, (T i).budget z x ≤ cutoff η (b i) (p i) (n i)) ∧
      2^(u i) + v i ≤ 4 * (n i)^C ∧ (T i).success ≤ 1/2 + δ := by
  intro η
  have hη : 0 < η := by unfold η; positivity
  have over := query_overhead hn hε hc hη (linear.mono fun _ h => h.1)
    (queries.mono fun _ h => h.2)
  filter_upwards [hn.eventually_ge_atTop C, linear, queries, width, trees, low.bound hη, over]
    with i ni bi pi wi ti li oi
  obtain ⟨hu, bits⟩ := ti
  obtain ⟨ht, ut, vt, bt, hi, plen⟩ := width_rounding hC ni bi.2 wi.1 wi.2
  have n2 : (2:ℝ) ≤ n i := by exact_mod_cast hC.trans ni
  have L : 1 ≤ Real.logb 2 (n i) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) n2
    rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at li
  let s := cutoff η (b i) (p i) (n i)
  have small : (T i).worst ≤ s := Nat.le_floor li
  have hs : (s:ℝ) ≤ η * ((b i:ℝ) / (p i * Real.logb 2 (n i))) := Nat.floor_le (by positivity)
  obtain ⟨pb, sb, err⟩ := budget_rounding hη (min_le_left _ _) pi.1 L hi (Nat.cast_nonneg _) oi hs
  have goal : 128 * ((C:ℝ)+1) * η ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  exact ⟨fun _ hz x => ((T i).budget_le_worst hz x).trans small, plen,
    (randomized_band (T i) pi.1 pb hu bits small ht ut vt bt (sb.trans_le bt)).trans
      (add_le_add le_rfl (err.trans goal))⟩

#print axioms Trial.budget_le_worst
#print axioms Trial.computes_of_edge
#print axioms Trial.randomized_count
#print axioms randomized_band
#print axioms width_rounding
#print axioms randomized_small_budgets
end Multi.LadderRounding
