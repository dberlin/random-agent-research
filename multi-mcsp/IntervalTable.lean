module

public import BinaryTable

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical Clone

variable {D : Type} {w m N : ℕ}

/-- Compare with a fixed threshold, including thresholds outside the address space.
At each step the most significant wire either suffices or is necessary. -/
theorem binaryThreshold (pos : Fin w → D) (c : ℕ) :
    ∃ t : Table D, Cost t (w + 2) ∧ ∀ n < 2^w, ∀ x u,
      matchBits pos (binaryCode w n) x u → (t x u ↔ c ≤ n) := by
  induction w generalizing c with
  | zero =>
    let t := if c = 0 then either (guard D) (neg (guard D)) else both (guard D) (neg (guard D))
    have h : Has [neg (guard D)].toFinset (guard D) := .inl (.inl rfl)
    have hn : Has [neg (guard D)].toFinset (neg (guard D)) := .inr (by simp)
    have step : Step [neg (guard D)].toFinset t := by
      unfold t; split
      · exact .disj h hn
      · exact .conj h hn
    refine ⟨t, ⟨_, .cons (.cons .nil (.inv (.inl (.inl rfl)))) step, le_rfl,
      .inr (by simp)⟩, ?_⟩
    intro n hn x u _
    have e : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    by_cases hc : c = 0 <;> simp [e, t, hc, both, either, neg, or_not]
  | succ w ih =>
    let lo := fun i : Fin w => pos i.castSucc
    let hi := mono {pos (Fin.last w)}
    obtain ⟨prev, ⟨l,hl,nl,avail⟩, spec⟩ := ih lo (if c ≤ 2^w then c else c - 2^w)
    let t := if c ≤ 2^w then either hi prev else both hi prev
    have input : Has l.toFinset hi := .inl (.inr ⟨_,rfl⟩)
    have step : Step l.toFinset t := by
      unfold t; split
      · exact .disj input avail
      · exact .conj input avail
    refine ⟨t, ⟨_, .cons hl step, by rw [List.length_cons]; omega, .inr (by simp)⟩, ?_⟩
    intro n hn x u bits
    have pow : 0 < 2^w := by positivity
    have low : matchBits lo (binaryCode w (n % 2^w)) x u := by
      intro i _
      simpa [lo, binaryCode, Nat.testBit_mod_two_pow, i.isLt] using
        bits i.castSucc (mem_univ _)
    have prevSpec := spec _ (Nat.mod_lt n pow) x u low
    have dq : n / 2^w < 2 := (Nat.div_lt_iff_lt_mul pow).mpr (by
      rwa [Nat.mul_comm, ← Nat.pow_succ])
    have top : hi x u ↔ 2^w ≤ n := by
      have hz : n / 2^w < 1 ↔ n < 2^w := by rw [Nat.div_lt_iff_lt_mul pow, Nat.one_mul]
      have bit := bits (Fin.last w) (mem_univ _)
      simp only [binaryCode, mem_filter, mem_univ, true_and, Fin.val_last,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at bit
      simp only [hi, mono, singleton_subset_iff, bit, Nat.mod_eq_of_lt dq]
      omega
    have rem : 2^w ≤ n → n = 2^w + n % 2^w := by
      intro le
      have one : n / 2^w = 1 := by
        have : 1 ≤ n / 2^w := (Nat.le_div_iff_mul_le pow).mpr (by simpa using le)
        omega
      simpa [one] using (Nat.div_add_mod n (2^w)).symm
    by_cases hc : c ≤ 2^w <;> by_cases h : n < 2^w <;>
      simp only [t, hc, ite_true, ite_false, either, both, top, prevSpec] <;>
      first | (rw [Nat.mod_eq_of_lt h]; omega) | (have := rem (by omega); omega)

/-- For a monotone list the rows strictly below a value form an initial segment.
The sentinel `m` closes the last run even when unused binary addresses remain. -/
private theorem cut (g : Fin m → ℕ) (hg : Monotone g) (y : ℕ) :
    ∃ c, ∀ n : ℕ, n < c ↔ ∃ i : Fin m, i.val = n ∧ g i < y := by
  let P := fun n : ℕ => ∃ i : Fin m, i.val = n ∧ g i < y
  have stop : ∃ n, ¬ P n := ⟨m, by rintro ⟨i,e,_⟩; exact i.isLt.ne e⟩
  refine ⟨Nat.find stop, fun n => ⟨fun h => not_not.mp (Nat.find_min stop h), ?_⟩⟩
  rintro ⟨i,rfl,hi⟩
  by_contra! le
  exact Nat.find_spec stop ⟨⟨_,le.trans_lt i.isLt⟩,rfl,(hg (Fin.mk_le_mk.mpr le)).trans_lt hi⟩

private def runAt (pos : Fin w → D) (g : Fin m → ℕ) (y : ℕ) : Table D :=
  fun x u => ∃ i, g i = y ∧ matchBits pos (binaryCode w i.val) x u

/-- One interval indicator is the difference of two threshold predicates. -/
private theorem runCost (pos : Fin w → D) (cap : m ≤ 2^w) (g : Fin m → ℕ)
    (hg : Monotone g) (y : ℕ) : Cost (runAt pos g y) (2*w + 6) := by
  obtain ⟨a,ha⟩ := cut g hg y
  obtain ⟨b,hb⟩ := cut g hg (y+1)
  obtain ⟨s,⟨l,hl,nl,hs⟩,sa⟩ := binaryThreshold pos a
  obtain ⟨t,⟨k,hk,nk,ht⟩,tb⟩ := binaryThreshold pos b
  have eq : runAt pos g y = both s (neg t) := by
    funext x u
    apply propext
    constructor
    · rintro ⟨i,hi,bits⟩
      have hi' := i.isLt.trans_le cap
      refine ⟨(sa _ hi' x u bits).mpr (le_of_not_gt ?_), ?_⟩
      · intro lt
        obtain ⟨j,e,hj⟩ := (ha _).mp lt
        rw [Fin.ext e,hi] at hj
        exact lt_irrefl _ hj
      · exact fun h => ((hb _).mpr ⟨i,rfl,by omega⟩).not_ge ((tb _ hi' x u bits).mp h)
    · rintro ⟨hs',ht'⟩
      obtain ⟨n,bits,_⟩ := binaryAddress pos x u
      have le := (sa _ n.isLt x u bits).mp hs'
      obtain ⟨i,ei,hiy⟩ := (hb n.val).mp (lt_of_not_ge (fun h => ht' ((tb _ n.isLt x u bits).mpr h)))
      have ge : ¬ g i < y := fun h => le.not_gt ((ha _).mpr ⟨i,ei,h⟩)
      exact ⟨i,by omega,by rw [ei]; exact bits⟩
  rw [eq]
  have ht' : Has (l ++ k).toFinset t := ht.mono (by simp)
  have hs' : Has (neg t :: (l ++ k)).toFinset s := by
    rw [List.toFinset_cons, List.toFinset_append]
    exact hs.mono fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have inv : Has (neg t :: (l ++ k)).toFinset (neg t) := .inr (by simp)
  refine ⟨_, .cons (.cons (concatenate hl hk) (.inv ht')) (.conj hs' inv),
    ?_, .inr (by simp)⟩
  simp only [List.length_cons, List.length_append]; omega

private theorem decodeRuns (pos : Fin w → D) (cap : m ≤ 2^w) (g : Fin m → ℕ)
    (hg : Monotone g) (k : ℕ) {l : List (Table D)} (hl : Program l) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ k * (2*w + 6) ∧
      ∀ y < k, Has (p ++ l).toFinset (runAt pos g y) := by
  induction k with
  | zero => exact ⟨[],hl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,np,prev⟩ := ih
    obtain ⟨q,hq,nq,last⟩ := runCost pos cap g hg k
    refine ⟨q ++ p, by rw [List.append_assoc]; exact concatenate hq hp, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]; omega
    · rw [List.append_assoc]
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact (prev i lt).mono (by simp)
      · exact last.mono (by simp)

/-- All `r` low-to-high bits of the quotient share the same interval indicators.
The result uses `binaryTable`, so unused addresses have all bits false. -/
theorem monotoneHighLookup (pos : Fin w → D) (f : Fin m → Fin N) (hf : Monotone f)
    (cap : m ≤ 2^w) (p r : ℕ) :
    let k := (N + 2^p - 1) / 2^p
    Fits (univ.image (binaryTable pos (fun i (j : Fin r) => ((f i).val / 2^p).testBit j.val)))
      (3 + k * (2*w + 7) + r * (k + 2)) := by
  intro k
  let g := fun i => (f i).val / 2^p
  have hg : Monotone g := fun _ _ h => Nat.div_le_div_right (hf h)
  have bound (i) : g i < k := by
    have pow : 0 < 2^p := by positivity
    apply (Nat.lt_div_iff_mul_lt pow).mpr
    have := Nat.div_mul_le_self (f i).val (2^p)
    unfold g
    omega
  let z : Table D := fun _ _ => False
  let l := [neg z, z, neg (guard D)]
  have hl : Program l := by
    have e : z = both (guard D) (neg (guard D)) := by funext x u; simp [z,both,neg]
    unfold l
    rw [e]
    exact .cons (.cons (.cons .nil (.inv (.inl (.inl rfl))))
      (.conj (.inl (.inl rfl)) (.inr (by simp)))) (.inv (.inr (by simp)))
  obtain ⟨q,hq,nq,all⟩ := decodeRuns pos cap g hg k hl
  let high := fun _ : Unit => neg z
  let low := fun (y : Fin k) (_ : Unit) => runAt pos g y.val
  let S := fun (j : Fin r) (_ : Unit) (y : Fin k) => univ.filter fun _ : Unit => y.val.testBit j.val
  obtain ⟨s,hs,ns,out⟩ := assembleTables high low S hq (.inr (by simp [l,z]))
    (fun _ => .inr (by simp [l,high])) (fun y _ => all _ y.isLt)
  refine ⟨_,hs,?_,?_⟩
  · simp only [Fintype.card_fin, Fintype.card_unit, pow_one, Nat.reduceSub, Nat.mul_one] at ns
    simp only [List.length_append, l, List.length_cons, List.length_nil]
    rw [show k * (2*w+7) = k * (2*w+6) + k by ring]
    omega
  intro t ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  have eq : binaryTable pos (fun i (j : Fin r) => (g i).testBit j.val) j =
      fun x u => ∃ b, high b x u ∧ ∃ y, unionOf (low y) (S j b y) x u := by
    funext x u
    apply propext
    constructor
    · rintro ⟨i,hbit,bits⟩
      exact ⟨(),by simp [high,neg,z],⟨_,bound i⟩,(),mem_filter.mpr ⟨mem_univ _,hbit⟩,i,rfl,bits⟩
    · rintro ⟨_,_,y,_,sel,i,e,bits⟩
      exact ⟨i,by change (g i).testBit j.val = true; rw [e]; exact (mem_filter.mp sel).2,bits⟩
  exact eq.symm ▸ out j

/-- On shortest binary addresses, the high part needs only logarithmically
many gates per possible quotient, uniformly over the split point. -/
theorem monotoneHighBits (pos : Fin (Nat.clog 2 m) → D) (f : Fin m → Fin N)
    (hf : Monotone f) (p : ℕ) :
    let k := (N + 2^p - 1) / 2^p
    Fits (univ.image (binaryTable pos (fun i (j : Fin (Nat.clog 2 N - p)) =>
      ((f i).val / 2^p).testBit j.val)))
      (7 * (k + 1) * (Nat.clog 2 m + Nat.clog 2 N + 1)) := by
  intro k
  obtain ⟨l,hl,nl,all⟩ := monotoneHighLookup pos f hf (Nat.le_pow_clog (by decide) m) p
    (Nat.clog 2 N - p)
  refine ⟨l,hl,nl.trans ?_,all⟩
  have h := Nat.mul_le_mul_right (k + 2) (Nat.sub_le (Nat.clog 2 N) p)
  unfold k at *
  linarith only [h, Nat.zero_le (Nat.clog 2 m), Nat.zero_le (Nat.clog 2 N),
    Nat.zero_le (((N + 2^p - 1) / 2^p) * Nat.clog 2 m),
    Nat.zero_le (((N + 2^p - 1) / 2^p) * Nat.clog 2 N)]

/-- The output word, including the zero padding for unused addresses, encodes
the whole quotient: no bits beyond the width in `monotoneHighBits` are needed. -/
theorem monotoneHighBits_spec (pos : Fin w → D) (f : Fin m → Fin N) (p : ℕ)
    (cap : m ≤ 2^w) (n : Fin (2^w)) {x : Bool} {u : Finset D}
    (bits : matchBits pos (binaryCode w n.val) x u) :
    let v := if h : n.val < m then (f ⟨n.val,h⟩).val / 2^p else 0
    let r := Nat.clog 2 N - p
    v < 2^r ∧ ∀ j : Fin r, binaryTable pos (fun i (j : Fin r) =>
      ((f i).val / 2^p).testBit j.val) j x u ↔ v.testBit j.val = true := by
  intro v r
  by_cases h : n.val < m
  · simp only [v, dite_eq_left h]
    refine ⟨(Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^p)).mpr ?_, fun j =>
      binaryTable_at pos _ j cap ⟨n.val,h⟩ bits⟩
    rw [← Nat.pow_add]
    exact (f ⟨n.val,h⟩).isLt.trans_le ((Nat.le_pow_clog (by decide) N).trans
      (Nat.pow_le_pow_right (by decide) (by unfold r; omega)))
  · simp only [v, dite_eq_right h]
    refine ⟨by positivity, ?_⟩
    intro j
    exact iff_of_false (binaryTable_unused pos _ j (le_of_not_gt h) n.isLt bits) (by simp)

#check monotoneHighBits_spec
#print axioms monotoneHighBits_spec
#check binaryThreshold
#print axioms binaryThreshold
#check monotoneHighLookup
#print axioms monotoneHighLookup
#check monotoneHighBits
#print axioms monotoneHighBits
end Multi.Lookup
end
