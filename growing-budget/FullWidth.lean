module

public import FairMasks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset Filter

/-- Remaining analytic inputs on a restricted marked law. The good pairs
are defined by owner counts and local channel inequalities. The fair-mask
reference decomposition is needed only for fixed masks with many useful pairs. -/
structure Restricted {m r w : ℕ} (L : Lists m r w) (s : Scale) (E : Finset (Input m)) (K : ℝ) where
  law : Law L
  tree : Partition r
  full : tree.Full (depth K)
  root : tree.leaves = univ
  G : Finset (Law.Pair m)
  nonempty : G.Nonempty
  sub : G ⊆ law.X ×ˢ law.live
  dense : law.X.card * law.live.card ≤ 2 * G.card
  regular : ∀ a ∈ G, law.Regular a tree (depth K) (D K)
  fair : ∀ R : Finset (Fin r), R.card ≤ D K →
    law.X.card * law.live.card ≤ 2 * (r+1)^(D K) * (law.useful R (cap K)).card →
    Nonempty (Packing law R s E)

theorem Restricted.cells {m r w : ℕ} {L : Lists m r w} {s : Scale} {E : Finset (Input m)}
    {K : ℝ} (hK : 1 ≤ K) (W : Restricted L s E K) : Nonempty (Cells L s E) := by
  have hd : 1 ≤ D K := by
    have hp : 0 < K+1 := by linarith
    unfold D
    exact Nat.one_le_of_lt (by positivity)
  obtain ⟨R,hR,h⟩ := W.law.common_mask hd W.full W.root W.G W.nonempty W.sub W.regular
  obtain ⟨pack⟩ := W.fair R hR (W.dense.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h))
  exact pack.toCells

/-- Restriction, local merges and the product-reference decomposition,
quantified independently of any graph. -/
def RestrictionEstimate (m : ℕ) (K : ℝ) :=
  ∀ L : Lists m (segments K) (width K m), L.domain.Nonempty →
    log ((2:ℝ)^m / L.domain.card) ≤ log (K*m+1) +
      ((segments K:ℝ)+1) * ((m:ℝ) / tower K * log 2) →
    ∃ s : Scale, InRange K s ∧ ∀ E : Finset (Input m),
      (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(s.rate*m*log 2)) → Nonempty (Restricted L s E K)

theorem list_of_restriction {m : ℕ} {K : ℝ} (hk : 1 ≤ K) (h : RestrictionEstimate m K) :
    ListEstimate m K := by
  intro L hL hd
  obtain ⟨s,hs,hE⟩ := h L hL hd
  refine ⟨s,hs,?_⟩
  intro E he
  obtain ⟨W⟩ := hE E he
  exact W.cells hk

namespace Program
variable {m N T : ℕ}

/-- In little-endian indexing the fixed leading bit is the last coordinate. -/
def leading (x : Input m) : Input (m+1) := Fin.snoc x true

/-- Replace each leading-true test by two parallel opposite tests of one
ordinary bit. This preserves the deadline exactly, with no state blowup. -/
def hardwire (P : Program (m+1) N) (j : Fin m) : Program m N where
  source := P.source
  sink := P.sink
  edge := fun a l b => match l with
    | none => P.edge a none b
    | some (i,v) => P.edge a (some (i.castSucc,v)) b ∨
        i = j ∧ P.edge a (some (Fin.last m,true)) b
  dag := by
    intro a l b h
    cases l with
    | none => exact P.dag _ _ _ h
    | some l =>
      rcases h with h | ⟨_,h⟩ <;> exact P.dag _ _ _ h

variable {P : Program (m+1) N} {a b : Fin N} {x : Input m}

lemma lower_path (j : Fin m) {l : List (Test (m+1))}
    (h : P.Path a b l) (hit : Hits (leading x) l) :
    ∃ u, (P.hardwire j).Path a b u ∧ Hits x u ∧ u.length = l.length := by
  induction h with
  | nil => exact ⟨[],.nil _,by simp [Hits],rfl⟩
  | free edge _ ih =>
    obtain ⟨u,hp,hh,hl⟩ := ih hit
    exact ⟨u,.free edge hp,hh,hl⟩
  | @read a b c l k edge _ ih =>
    obtain ⟨u,hp,hh,hl⟩ := ih (fun i hi => hit i (List.mem_cons_of_mem _ hi))
    have he := hit k (by simp)
    rcases k with ⟨k,v⟩
    cases k using Fin.lastCases with
    | last =>
      have hv : true = v := by simpa [leading] using he
      subst v
      refine ⟨(j,x j)::u,.read (Or.inr ⟨rfl,edge⟩) hp,?_,by simp [hl]⟩
      simpa [Hits] using hh
    | cast k =>
      have hv : x k = v := by simpa [leading] using he
      refine ⟨(k,v)::u,.read (Or.inl edge) hp,?_,by simp [hl]⟩
      simpa [Hits,hv] using hh

lemma lift_path (j : Fin m) {l : List (Test m)}
    (h : (P.hardwire j).Path a b l) (hit : Hits x l) :
    ∃ u, P.Path a b u ∧ Hits (leading x) u ∧ u.length = l.length := by
  induction h with
  | nil => exact ⟨[],.nil _,by simp [Hits],rfl⟩
  | free edge _ ih =>
    obtain ⟨u,hp,hh,hl⟩ := ih hit
    exact ⟨u,.free edge hp,hh,hl⟩
  | @read a b c l k edge _ ih =>
    obtain ⟨u,hp,hh,hl⟩ := ih (fun i hi => hit i (List.mem_cons_of_mem _ hi))
    have he := hit k (by simp)
    rcases k with ⟨k,v⟩
    have hv : x k = v := he
    rcases edge with edge | ⟨_,edge⟩
    · refine ⟨(k.castSucc,v)::u,.read edge hp,?_,by simp [hl]⟩
      simpa [Hits,leading,hv] using hh
    · refine ⟨(Fin.last m,true)::u,.read edge hp,?_,by simp [hl]⟩
      simpa [Hits,leading] using hh

theorem hardwire_iff (j : Fin m) : (P.hardwire j).Accept T x ↔ P.Accept T (leading x) := by
  constructor
  · rintro ⟨l,hp,hh,hl⟩
    obtain ⟨u,hu,hv,he⟩ := lift_path j hp hh
    exact ⟨u,hu,hv,he.le.trans hl⟩
  · rintro ⟨l,hp,hh,hl⟩
    obtain ⟨u,hu,hv,he⟩ := lower_path j hp hh
    exact ⟨u,hu,hv,he.le.trans hl⟩

/-- The original machine may query any of its `n` bits, including the
known leading one. Only one witness by `T` per prime is needed. -/
def TestsPrimes : {n : ℕ} → Program n N → ℕ → Prop
  | 0, _, _ => False
  | m+1, P, T =>
    (∀ x : Input m, (value x).Prime → P.Accept T (leading x)) ∧
    (∀ x : Input m, P.Accept T (leading x) → ∀ q : ℕ, q.Prime → q ≤ 2^((m+1)/6) → ¬ q ∣ value x)

/-- Full input length, polynomial state count, actual integer deadlines.
Only the analytic restriction and arithmetic moment estimates are premises. -/
theorem full_width_lower_bound
    (restrictions : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → RestrictionEstimate m K)
    (moments : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m →
      ∀ s, InRange K s → s.MomentEstimate m)
    (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {N T : ℕ} (P : Program n N),
      N ≤ n^d → P.TestsPrimes T → rateConstant * timeScale n ≤ T := by
  have listEst : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → ListEstimate m K := by
    filter_upwards [restrictions] with m h K hk hm
    exact list_of_restriction hk (h K hk hm)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (growing_budget listEst moments d)
  filter_upwards [eventually_ge_atTop (n₀+2)] with n hn N T P hs hp
  cases n with
  | zero => omega
  | succ m =>
    let j : Fin m := ⟨0,by omega⟩
    rw [Nat.cast_succ]
    apply h₀ m (by omega) (P.hardwire j) hs
    · exact fun x hx => (hardwire_iff j).mpr (hp.1 x hx)
    · exact fun x hx => hp.2 x ((hardwire_iff j).mp hx)

#print axioms hardwire_iff
#print axioms full_width_lower_bound
end Program
end GrowingBudget
