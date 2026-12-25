module

public import TableAssembly

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical Clone

variable {D : Type} {R : Type*} {M h b ell w : ℕ}

/-- Little-endian bits, with position zero the least significant. -/
def binaryCode (w n : ℕ) : Finset (Fin w) :=
  univ.filter fun i => n.testBit i.val

theorem binaryCode_inj {m n : ℕ} (hm : m < 2^w) (hn : n < 2^w)
    (e : binaryCode w m = binaryCode w n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.mod_eq_of_lt hm, ← Nat.mod_eq_of_lt hn, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · have eq := Finset.ext_iff.mp e ⟨i,hi⟩
    simpa [binaryCode, hi] using eq
  · simp [hi]

/-- Every assignment on the address wires represents a unique in-range numeral. -/
theorem binaryAddress (pos : Fin w → D) (x : Bool) (u : Finset D) :
    ∃! n : Fin (2^w), matchBits pos (binaryCode w n.val) x u := by
  let code := fun n : Fin (2^w) => binaryCode w n.val
  have inj : Function.Injective code := fun i j e =>
    Fin.ext (binaryCode_inj i.isLt j.isLt e)
  have bij := (Fintype.bijective_iff_injective_and_card code).mpr ⟨inj, by simp⟩
  obtain ⟨n,hn⟩ := bij.2 (univ.filter fun i => pos i ∈ u)
  have spec (i : Fin (2^w)) :
      matchBits pos (binaryCode w i.val) x u ↔ code i = univ.filter fun j => pos j ∈ u := by
    simp [matchBits, Finset.ext_iff, code, iff_comm]
  exact ⟨n,(spec n).mpr hn, fun i hi => inj (((spec i).mp hi).trans hn.symm)⟩
 
/-- A fixed-width address reads the corresponding word, or zero if absent. -/
def binaryTable (pos : Fin w → D) (word : Fin M → R → Bool) (r : R) : Table D :=
  fun x u => ∃ a, word a r = true ∧ matchBits pos (binaryCode w a.val) x u

theorem binaryTable_at (pos : Fin w → D) (word : Fin M → R → Bool) (r : R)
    (cap : M ≤ 2^w) (a : Fin M) {x : Bool} {u : Finset D}
    (ha : matchBits pos (binaryCode w a.val) x u) :
    binaryTable pos word r x u ↔ word a r = true := by
  refine ⟨?_, fun bit => ⟨a,bit,ha⟩⟩
  rintro ⟨i,bit,hi⟩
  have eq : i = a := Fin.ext (binaryCode_inj (i.isLt.trans_le cap) (a.isLt.trans_le cap)
    (Finset.ext fun j => (hi j (mem_univ _)).symm.trans (ha j (mem_univ _))))
  exact eq ▸ bit

theorem binaryTable_unused (pos : Fin w → D) (word : Fin M → R → Bool) (r : R)
    {n : ℕ} (out : M ≤ n) (hn : n < 2^w) {x : Bool} {u : Finset D}
    (ha : matchBits pos (binaryCode w n) x u) : ¬ binaryTable pos word r x u := by
  rintro ⟨i,_,hi⟩
  have eq := binaryCode_inj (i.isLt.trans_le out |>.trans hn) hn
    (Finset.ext fun j => (hi j (mem_univ _)).symm.trans (ha j (mem_univ _)))
  exact (i.isLt.trans_le out).ne eq

private theorem splitMatch (pos : Fin (h+b) → D) (n : ℕ) (x : Bool) (u : Finset D) :
    matchBits pos (binaryCode (h+b) n) x u ↔
      matchBits (fun i : Fin h => pos ⟨i.val+b, by omega⟩) (binaryCode h (n / 2^b)) x u ∧
      matchBits (fun i : Fin b => pos ⟨i.val, by omega⟩) (binaryCode b (n % 2^b)) x u := by
  simp only [matchBits, binaryCode, mem_filter, mem_univ, true_and, forall_const,
    Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Fin.isLt, decide_true, Bool.true_and]
  constructor
  · intro e
    exact ⟨fun i => e ⟨i.val+b, by omega⟩, fun i => e ⟨i.val, by omega⟩⟩
  · rintro ⟨top,bot⟩ ⟨i,hi⟩
    by_cases lt : i < b
    · exact bot ⟨i,lt⟩
    · simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt lt)] using top ⟨i-b, by omega⟩

private theorem quotient_lt {n m d : ℕ} (hn : n < m) (hd : 0 < d) :
    n / d < (m + d - 1) / d := by
  apply (Nat.lt_div_iff_mul_lt hd).mpr
  have := Nat.div_mul_le_self n d
  omega

/-- Decode each genuine tag just once, independently of batch padding. -/
private theorem decodeRange (pos : Fin w → D) (m : ℕ) {l : List (Table D)} (hl : Program l) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ m * (2 + w * 2) ∧
      ∀ i < m, Has (p ++ l).toFinset (matchBits pos (binaryCode w i)) := by
  induction m with
  | zero => exact ⟨[],hl,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨p,hp,np,prev⟩ := ih
    obtain ⟨q,hq,nq,last⟩ := matchCost pos (binaryCode w m)
    rw [Fintype.card_fin] at nq
    refine ⟨q ++ p,by rw [List.append_assoc]; exact concatenate hq hp,?_,?_⟩
    · rw [List.length_append, Nat.succ_mul]; omega
    · rw [List.append_assoc]
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact (prev i lt).mono (by simp)
      · exact last.mono (by simp)

/-- Consecutive-address specialization of `lookup`. Use its assembly stage directly
so the low decoder has only `2^b` outputs: trailing batch slots reuse the false wire.
Without capacity the bound still holds for the OR of rows sharing a code. -/
theorem binaryLookup [Fintype R] (pos : Fin (h+b) → D) (word : Fin M → R → Bool)
    (hell : 0 < ell) :
    let blocks := (M + 2^b - 1) / 2^b
    let batches := (2^b + ell - 1) / ell
    Fits (univ.image (binaryTable pos word))
      (2 + blocks * (2 + h * 2) + 2^b * (2 + b * 2) +
        batches * (2^ell - 1) + Fintype.card R * blocks * (batches + 2)) := by
  intro blocks batches
  let hi := fun i : Fin h => pos ⟨i.val+b, by omega⟩
  let lo := fun i : Fin b => pos ⟨i.val, by omega⟩
  let z : Table D := fun _ _ => False
  let l := [z, neg (guard D)]
  have base : Program l := by
    have e : z = both (guard D) (neg (guard D)) := by funext x u; simp [z,both,neg]
    unfold l
    rw [e]
    exact .cons (.cons .nil (.inv (.inl (.inl rfl))))
      (.conj (.inl (.inl rfl)) (.inr (by simp)))
  obtain ⟨p,hp,np,top⟩ := decodeRange hi blocks base
  obtain ⟨q,hq,nq,bot⟩ := decodeRange lo (2^b) hp
  have hz : Has (q ++ (p ++ l)).toFinset z := .inr (by simp [l])
  let high := fun t : Fin blocks => matchBits hi (binaryCode h t.val)
  let low := fun (j : Fin batches) (i : Fin ell) =>
    if ell * j.val + i.val < 2^b then matchBits lo (binaryCode b (ell * j.val + i.val)) else z
  let S := fun (r : R) (t : Fin blocks) (j : Fin batches) =>
    univ.filter fun i : Fin ell => ∃ a : Fin M, word a r = true ∧
      a.val / 2^b = t.val ∧ a.val % 2^b = ell * j.val + i.val
  have avail (j i) : Has (q ++ (p ++ l)).toFinset (low j i) := by
    unfold low
    split
    · exact bot _ ‹_›
    · exact hz
  obtain ⟨s,hs,ns,all⟩ := assembleTables high low S hq hz
    (fun t => (top _ t.isLt).mono (by simp)) avail
  refine ⟨_,hs,?_,?_⟩
  · simp only [Fintype.card_fin] at ns
    simp only [List.length_append, l, List.length_cons, List.length_nil]
    omega
  intro f hf
  obtain ⟨r,_,rfl⟩ := mem_image.mp hf
  have posB : 0 < 2^b := by positivity
  have eq : binaryTable pos word r = fun x u =>
      ∃ t, high t x u ∧ ∃ j, unionOf (low j) (S r t j) x u := by
    funext x u
    apply propext
    constructor
    · rintro ⟨a,bit,ha⟩
      obtain ⟨hh,hl⟩ := (splitMatch pos a.val x u).mp ha
      have rem := Nat.mod_lt a.val posB
      refine ⟨⟨_,quotient_lt a.isLt posB⟩,hh,⟨_,quotient_lt rem hell⟩,
        ⟨_,Nat.mod_lt (a.val % 2^b) hell⟩,mem_filter.mpr
          ⟨mem_univ _,a,bit,rfl,(Nat.div_add_mod _ _).symm⟩,?_⟩
      simpa only [low,Nat.div_add_mod,ite_eq_left rem] using hl
    · rintro ⟨t,ht,j,i,mem,hs'⟩
      obtain ⟨a,bit,et,ei⟩ := (mem_filter.mp mem).2
      refine ⟨a,bit,(splitMatch pos a.val x u).mpr ⟨?_,?_⟩⟩
      · rw [et]; exact ht
      · unfold low at hs'
        rw [← ei, ite_eq_left (Nat.mod_lt _ posB)] at hs'
        exact hs'
  rw [eq]
  exact all r

#check binaryAddress
#print axioms binaryAddress
#check binaryLookup
#print axioms binaryLookup
#check binaryTable_at
#print axioms binaryTable_at
#check binaryTable_unused
#print axioms binaryTable_unused
end Multi.Lookup
end
