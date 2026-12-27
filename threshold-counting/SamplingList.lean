module

public import Progressions

@[expose] public section

namespace ThresholdCounting
open Finset

variable {m K Q : ℕ}

/-- Enumerate occurrences directly, never scanning the ambient interval. -/
def samplingList (hm : 0 < m) (K Q : ℕ) : List (Fin m × ℚ) :=
  (List.finRange K).flatMap fun i =>
    let p := primeAt i
    let w := (K : ℚ)⁻¹ * (p : ℚ)⁻¹ * (Q : ℚ)⁻¹
    (List.finRange p).flatMap fun j =>
      let y := m * j.val / p
      (List.finRange Q).map fun a => (⟨(y + a.val) % m, Nat.mod_lt _ hm⟩, w)

def listWeight (l : List (Fin m × ℚ)) (t : Fin m) : ℚ :=
  (l.map fun x => if x.1 = t then x.2 else 0).sum

private lemma map_fin {T : Type} [AddCommMonoid T] {n : ℕ} (f : Fin n → T) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

lemma samplingList_length (hm : 0 < m) (K Q : ℕ) :
    (samplingList hm K Q).length ≤ K * (32*(K+1)^2 * Q) := by
  simp only [samplingList, List.length_flatMap, List.length_map, List.length_finRange, map_fin,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  calc
    _ ≤ ∑ _ : Fin K, 32*(K+1)^2 * Q := sum_le_sum fun i _ => Nat.mul_le_mul_right _ (prime_bound i)
    _ = _ := by simp

/-- Even with zero requested primes or shifts no zero-weight occurrence
is emitted: the two list indices witness positivity of the counts. -/
lemma samplingList_pos (hm : 0 < m) (K Q : ℕ) (v : Fin m × ℚ)
    (hv : v ∈ samplingList hm K Q) : 0 < v.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
  have hk : 0 < K := Nat.zero_lt_of_lt i.isLt
  have hp : 0 < primeAt i := Nat.zero_lt_of_lt j.isLt
  have hq : 0 < Q := Nat.zero_lt_of_lt a.isLt
  dsimp only
  positivity

lemma listWeight_support (l : List (Fin m × ℚ)) (t : Fin m)
    (pos : ∀ v ∈ l, 0 < v.2) :
    0 ≤ listWeight l t ∧ (t ∈ l.map Prod.fst ↔ listWeight l t ≠ 0) := by
  induction l with
  | nil => simp [listWeight]
  | cons v l ih =>
    obtain ⟨nonneg,iff⟩ := ih fun u hu => pos u (List.mem_cons_of_mem _ hu)
    have pv := pos v (by simp)
    rw [show listWeight (v :: l) t = (if v.1 = t then v.2 else 0) + listWeight l t by
      simp only [listWeight,List.map_cons,List.sum_cons],List.map_cons,List.mem_cons]
    by_cases h : v.1 = t
    · have hp := add_pos_of_pos_of_nonneg pv nonneg
      rw [ite_eq_left h]
      exact ⟨hp.le,fun _ => hp.ne',fun _ => Or.inl h.symm⟩
    · rw [ite_eq_right h,zero_add,or_iff_right (Ne.symm h)]
      exact ⟨nonneg,iff⟩

lemma samplingList_weight (hm : 0 < m) (K Q : ℕ) :
    listWeight (samplingList hm K Q) = rationalSampler hm K Q := by
  funext t
  simp only [listWeight, samplingList, List.map_flatMap, List.map_map, Function.comp_def]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def, map_fin,
    rationalSampler, Fintype.sum_sigma, Fintype.sum_prod_type, sample]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  congr 1

/-- `η` is the desired cyclic bias. For general real frequencies use the
smaller value specified by `progressionList`. -/
def cyclicList (hm : 0 < m) (b : ℕ) (η : ℚ) :=
  samplingList hm ⌈4 * ((b : ℚ)+1) / η⌉₊ ⌈32 / η^2⌉₊

lemma cyclicList_eq (hm : 0 < m) (b : ℕ) (η : ℚ) :
    cyclicList hm b η = samplingList hm (primeCount b η) (shiftCount η) := by
  have cast (q : ℚ) : ⌈q⌉₊ = ⌈(q : ℝ)⌉₊ := by
    apply le_antisymm <;> rw [Nat.ceil_le]
    · exact_mod_cast (Nat.le_ceil (q : ℝ))
    · exact_mod_cast (Nat.le_ceil q)
  unfold cyclicList primeCount shiftCount
  rw [cast, cast (32 / η^2)]
  push_cast; rfl

lemma cyclicList_weight (hm : 0 < m) (b : ℕ) (η : ℚ) (t : Fin m) :
    (listWeight (cyclicList hm b η) t : ℝ) = cyclic hm b η t := by
  rw [cyclicList_eq, samplingList_weight]; rfl

def progressionList (hm : 0 < m) (η : ℚ) : List (Fin m × ℚ) :=
  if m = 1 then [(⟨0,hm⟩, 1)]
  else
    let b := Nat.clog 2 m
    cyclicList hm b (η / (16 * ((b : ℚ)+1)))

/-- Executable version of the progression sampler, counting repeated entries. -/
theorem progressionList_valid (hm : 0 < m) {η : ℚ} (he : 0 < η) :
    let b := Nat.clog 2 m
    let ξ := (η : ℝ) / (16 * ((b : ℝ)+1))
    let l := progressionList hm η
    l.length ≤ sampleCount b ξ ∧ (∀ t, 0 ≤ listWeight l t) ∧ (∑ t, listWeight l t = 1) ∧
      ∀ θ : ℝ, ‖mix (fun t => (listWeight l t : ℝ)) (fun t => turn (θ * t.val)) -
        mix (uniform m) (fun t => turn (θ * t.val))‖ ≤ η := by
  by_cases h : m = 1
  · subst m
    intro b ξ l
    have hx : 0 < ξ := by unfold ξ; positivity
    have hk : 0 < primeCount b ξ := Nat.ceil_pos.mpr (by positivity)
    have hq : 0 < shiftCount ξ := Nat.ceil_pos.mpr (by positivity)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 < sampleCount b ξ
      unfold sampleCount; positivity
    · intro t; have e : t = ⟨0, hm⟩ := Subsingleton.elim _ _
      simp [e, l, progressionList, listWeight]
    · simp [l, progressionList, listWeight]
    · intro θ
      simp [l, progressionList, listWeight, mix, uniform, he.le]
  intro b ξ l
  have eq : l = samplingList hm (primeCount b ξ) (shiftCount ξ) := by
    unfold l progressionList
    rw [ite_eq_right h, cyclicList_eq]; unfold ξ b; push_cast; rfl
  have t := progression_sampler hm (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) m)
    (show (0:ℝ) < η by exact_mod_cast he)
  rw [eq, samplingList_weight]
  exact ⟨samplingList_length hm _ _, t.1, t.2.1, t.2.2.2⟩

end ThresholdCounting
