module

public import PrismWriterDictionaryOrder
public import PrismWriterSelectorFamilies
import all PrismWriterSelectorFamilies
import all PrismWriterSelector
import all ReferenceSelector

@[expose] public section
noncomputable section
namespace Multi.PrismWriter.DictionaryOrder
open Classical Finset Lookup OrderReversal Prism Clone Reference Selector

attribute [local instance high] Reference.tableEq

variable {n k m o t a : ℕ}

private abbrev Ix (n : ℕ) := Fin (rows n).length
private def atRow (i : Ix n) := (rows n).get i
private def group (i : Ix n) := serial (tag (atRow i))

private theorem group_mono (hn : 2 ≤ n) : Monotone (group (n := n)) := by
  intro i l il
  have h := sorted n il
  change group i * n + rank (atRow i) ≤ group l * n + rank (atRow l) at h
  by_contra! e
  have b := Nat.mul_le_mul_right n e
  rw [Nat.succ_mul] at b
  have := rank_lt hn (atRow l)
  omega

/-- Preserve monotonicity even off a tag, on the whole common address domain. -/
private def clipped (hn : 2 ≤ n) (t : Tag) (i : Ix n) : Fin n :=
  if group i < serial t then ⟨0,by omega⟩
  else if serial t < group i then ⟨n-1,by omega⟩
  else ⟨rank (atRow i),rank_lt hn _⟩

private theorem clipped_mono (hn : 2 ≤ n) (t : Tag) : Monotone (clipped hn t) := by
  intro i l le
  have h := group_mono hn le
  have hi := rank_lt hn (atRow i)
  have hl := rank_lt hn (atRow l)
  unfold clipped
  split_ifs <;> simp only [Fin.mk_le_mk] <;> try omega
  exact rank_mono le (serial_injective (show group i = group l by omega))

private theorem groupRead (h : Scale k m n) (lim : o+(rows n).length ≤ m) (v : ℕ) :
    Reads m o (fun i : Ix n => fun _ (_ : Finset (CodeBit n)) => v ≤ group i) (unitCost k) := by
  have hn := h.pos
  let flag (i : Ix n) : Fin n := if v ≤ group i then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have sortedFlag : Monotone flag := by
    intro i l le
    have := group_mono hn le
    unfold flag
    split_ifs <;> simp only [Fin.mk_le_mk] <;> omega
  let bit : Addr n := ⟨0,Nat.clog_pos (by decide) hn⟩
  apply (orderedRead h (bitRead (D := CodeBit n) bit) flag sortedFlag lim).change (by omega)
  intro i b u
  by_cases e : v ≤ group i <;> simp [flag,bit,e]

private theorem oneRead (h : Scale k m n) (lim : o+(rows n).length ≤ m) (t : Tag) :
    Reads m o (fun i : Ix n => fun b u => tag (atRow i) = t → mono (atRow i).val b u)
      (4*unitCost k+5) := by
  have hn := h.pos
  let dec (r : Fin n) := match t with
    | .inl j => mono (mask n j.val r.val)
    | .inr (j,_) => mono (part n j.val r.val)
  have hw : 0 < bits n := Nat.log_pos (by decide) hn
  have decode : Reads n 0 dec (decodeCost n) := by
    unfold dec
    cases t with
    | inl j =>
      let B := block n j.val
      have small : B.card ≤ Nat.log 2 n := block_small hw _
      have bound : 2^B.card ≤ n := (Nat.pow_le_pow_right (by decide) small).trans
        (Nat.pow_log_le_self 2 (by omega))
      have le : B.card ≤ Nat.clog 2 n := by
        rw [← Nat.clog_pow 2 B.card (by decide)]
        exact Nat.clog_mono_right 2 bound
      exact localRead B (fun x => (B.equivFin x).castLE le)
    | inr z =>
      obtain ⟨j,s⟩ := z
      exact (labelRead n (univ.filter fun p => index p / bits n ≤ j.val)).change le_rfl
        (fun i _ _ => by rw [← part_eq j.val hw i])
  have cost := orderedRead h decode (clipped hn t) (clipped_mono hn t) lim
  have guard := (groupRead h lim (serial t)).and (groupRead h lim (serial t+1)).not
  apply (guard.and cost.not).not.change (by have := h.bounds.1; omega)
  intro i b u
  have same : (serial t ≤ group i ∧ ¬ serial t+1 ≤ group i) ↔ tag (atRow i) = t :=
    ⟨fun h => serial_injective (show group i = serial t by omega),fun e => by simp [group,e]⟩
  change (¬((serial t ≤ group i ∧ ¬ serial t+1 ≤ group i) ∧ ¬dec (clipped hn t i) b u)) ↔ _
  rw [same,not_and,not_not]
  by_cases e : tag (atRow i) = t
  · have eq : (clipped hn t i).val = rank (atRow i) := by simp [clipped,group,e]
    have he := entry (atRow i)
    rw [e] at he
    suffices heq : dec (clipped hn t i) = mono (atRow i).val by rw [heq]
    unfold dec
    cases t with
    | inl j => exact congrArg mono (by rw [eq,he.2.2])
    | inr z =>
      obtain ⟨j,s⟩ := z
      exact congrArg mono (by rw [eq,he.2.2.2.2])
  · simp [e]

/-- Zero outside the actual dictionary, also when the address bus is wider
than the table. Cost is independent of the number of dyadic pieces. -/
theorem cost (h : Limits k m n) (lim : o+(aux n).card ≤ m) :
    Cost (segment m o ((words n).map mono)) (50000*unitCost k) := by
  have len : (rows n).length = (aux n).card := by simp [rows]
  have bound : o+(rows n).length ≤ m := by rwa [len]
  let p (t : Tag) (i : Ix n) : Table (CodeBit n) := fun b u =>
    tag (atRow i) = t → mono (atRow i).val b u
  have read := allRead univ p (fun t _ => oneRead h.scale bound t)
  have decode : Reads m o (fun i : Ix n => mono (atRow i).val)
      (2 + 8448*(4*unitCost k+5+1)) := by
    apply read.change (by simp [Tag,Boundary,Fintype.card_sum])
    intro i b u
    simp [p]
  have eq : List.ofFn (fun i : Ix n => mono (atRow i).val) = (words n).map mono := by
    apply List.ext_getElem
    · simp [words,Ix]
    · intro i hi he
      simp only [words,List.getElem_map,List.getElem_ofFn,atRow,List.get_eq_getElem]
  apply cost_le (finish decode bound eq)
  have := h.scale.bounds.2.1
  omega

def dictionaries : Dictionaries := ⟨fun t => words (36*t),fun _ => words_set _,fun _ => words_nodup _⟩

theorem sublinear : dictionaries.Sublinear := by
  intro η hη
  obtain ⟨z,hz⟩ := exists_nat_gt (204 / η)
  obtain ⟨K,hK⟩ := uniform_error z
  refine ⟨2^K,?_⟩
  intro t ht
  have pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  let k := Nat.log 2 (12*t)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  obtain ⟨big,batch,small⟩ := hK k hk
  have h := familyLimits big batch pos (Nat.lt_pow_succ_log_self (by decide) _)
  refine ⟨_,cost h (by change 0 + (aux (36*t)).card ≤ (aux (36*t)).card + _; omega),?_⟩
  have le := small.trans (Nat.pow_log_le_self 2 (show 12*t ≠ 0 by omega))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < z+4 by positivity)
  have huge := (div_lt_iff₀ hη).mp hz
  have a := (Nat.cast_le (α := ℝ)).mpr le
  push_cast at a ⊢
  have b := mul_le_mul_of_nonneg_right (show (204:ℝ) ≤ (z+4)*η by linarith only [huge,hη])
    (show (0:ℝ) ≤ t by positivity)
  have c := mul_nonneg (show (0:ℝ) ≤ z+4 by positivity) (show (0:ℝ) ≤ unitCost k by positivity)
  linarith only [a,b,c]

theorem bounds (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ t ≥ T, ReferenceBounds (dictionaries.y t) (dictionaries.z t) (η*t) :=
  dictionaries.bounds sublinear η hη

theorem reversal (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, Reversal (dictionaries.y t) (dictionaries.z t) (ε*t) :=
  dictionaries.reversal sublinear ε hε

theorem writer (d : Instance) (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (lo : 2^k ≤ d.n) (hi : d.n < 2^(k+1)) :
    let m := base (constructed d)
    let T := targets (code d.size) (aux d.size) (constructed d)
    ∃ L : Fin m ≃ T, List.ofFn (fun i => (L i).val) = reference d (words d.size) ∧
      Fits {address (binaryTag m) (fun i => (L i).val)} (50000*unitCost k+3*d.n/2+211*unitCost k+2) ∧
      ∀ L' : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L' i).val)}
        (m+50000*unitCost k+3*d.n/2+212*unitCost k+3) :=
  writer_selector d hk hj lo hi _ (words_set _) (words_nodup _)
    (cost (writer_limits d hk hj lo hi) (by rw [zero_add]; exact Nat.le_add_right _ _))

theorem writer_no (ha : 0 < a) (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (lo : 2^k ≤ 4*a) (hi : 4*a < 2^(k+1)) :
    let d := cliqueInput a ha
    let m := base (constructed d)
    let T := targets (code d.size) (aux d.size) (constructed d)
    ∃ L : Fin m ≃ T, List.ofFn (fun i => (L i).val) = reference d (words d.size) ∧
      Fits {address (binaryTag m) (fun i => (L i).val)} (50000*unitCost k+240*unitCost k+2) :=
  writer_no_selector ha hk hj lo hi _ (words_set _) (words_nodup _)
    (cost (writer_limits (cliqueInput a ha) hk hj lo hi)
      (by rw [zero_add]; exact Nat.le_add_right _ _))

#check cost
#check sublinear
#check bounds
#check reversal
#check writer
#check writer_no
#print axioms cost
#print axioms sublinear
#print axioms bounds
#print axioms reversal
#print axioms writer
#print axioms writer_no

end Multi.PrismWriter.DictionaryOrder
