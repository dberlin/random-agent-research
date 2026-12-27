module

public import ExactFeedback

/-! Theorem 10: the exact feedback threshold for one forward bit. -/

@[expose] public section

namespace SelectiveLookup

open Finset Matrix Module

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]

omit [Nonempty I] in
/-- Vary one coordinate of a constant tuple. Its change as a character is a
pair difference, even when the tuple length is even. -/
private theorem oddVec_change [DecidableEq I] (a j : ι) (i : I) :
    oddVec (Function.update (fun _ : I => a) i j) - oddVec (fun _ : I => a) =
      Pi.single j 1 - Pi.single a 1 := by
  funext k
  let g : Vec ι := Pi.single k 1
  have he : ∑ t : I, (g (Function.update (fun _ : I => a) i j t) - g a) = g j - g a := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  rw [Finset.sum_sub_distrib, sum_lookup_eq, sum_lookup_eq (fun _ : I => a)] at he
  dsimp only [g] at he
  rw [dotProduct_single, dotProduct_single, mul_one, mul_one] at he
  simpa [Pi.single_apply, eq_comm] using he

/-- The odd vectors lie in a single parity layer, and every affine space
covering them contains all even vectors in its direction space. -/
theorem oddVec_covered_one [Nonempty ι] (q : ℕ) :
    Covered (Set.range (oddVec : (I → ι) → Vec ι)) q 1 ↔ Fintype.card ι - 1 ≤ q := by
  classical
  let a : ι := Classical.arbitrary ι
  let x : I → ι := fun _ => a
  let T : Finset (Vec ι) := {1}
  have dim : finrank (ZMod 2) (perp T) = Fintype.card ι - 1 := by
    have h := finrank_perp_add T
    rw [show (T : Set (Vec ι)) = {(1 : Vec ι)} by simp [T],
      finrank_span_singleton (one_ne_zero : (1 : Vec ι) ≠ 0)] at h
    omega
  constructor
  · rintro ⟨F, hdim, hcov⟩
    have mem (y : I → ι) : oddVec y - (F 0).1 ∈ (F 0).2 := by
      obtain ⟨i, hi⟩ := hcov _ ⟨y, rfl⟩
      rwa [Subsingleton.elim i 0] at hi
    have hsub : perp T ≤ (F 0).2 := by
      intro v hv
      have hv0 : ∑ j, v j = 0 := by
        simpa [dotProduct] using (mem_perp.mp hv) 1 (by simp [T])
      have pair (j : ι) : Pi.single j 1 - Pi.single a 1 ∈ (F 0).2 := by
        let i : I := Classical.arbitrary I
        rw [← oddVec_change a j i]
        simpa [x] using (F 0).2.sub_mem (mem (Function.update x i j)) (mem x)
      have expand : ∑ j, v j • (Pi.single j 1 : Vec ι) = v := by
        funext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      have h := (F 0).2.sum_mem (t := univ) (fun j _ => (F 0).2.smul_mem (v j) (pair j))
      simpa only [smul_sub, Finset.sum_sub_distrib, expand, ← Finset.sum_smul, hv0,
        zero_smul, sub_zero] using h
    rw [← dim]
    exact (Submodule.finrank_mono hsub).trans (hdim 0)
  · intro hq
    refine ⟨fun _ => (oddVec x, perp T), fun _ => dim.le.trans hq, ?_⟩
    rintro _ ⟨y, rfl⟩
    refine ⟨0, mem_perp.mpr ?_⟩
    intro g hg
    obtain rfl : g = 1 := Finset.mem_singleton.mp hg
    simp only [sub_dotProduct, ← sum_lookup_eq, Pi.one_apply, sub_self]

/-- **Theorem 10, last assertion.** For the original family, one forward
bit is sufficient and necessary exactly at feedback budget `M - 1` or above. -/
theorem theorem10_single_forward (I : Type) [Fintype I] [Nonempty I]
    (hM : 4 ≤ Fintype.card ι) (q : ℕ) :
    exactForward (oddVec : (I → ι) → Vec ι) q = 1 ↔ Fintype.card ι - 1 ≤ q := by
  let _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨x, y, hxy⟩ := oddVec_ne (I := I) hab
  let f := (oddVec : (I → ι) → Vec ι)
  have hne : {r | Feasible f r q}.Nonempty := by
    obtain ⟨P, hp, hf, hc⟩ := (feasible_zero_iff f (Nat.clog 2 (Set.range f).ncard)).mpr
      ((Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp le_rfl)
    exact ⟨_, P, hp, by omega, hc⟩
  have hmin : Feasible f (exactForward f q) q := Nat.sInf_mem hne
  change exactForward f q = 1 ↔ _
  constructor
  · intro hone
    rw [hone] at hmin
    obtain ⟨P, hp, hf, hc⟩ := hmin
    have ok : Feasible f 1 (max 1 q) := ⟨P, hp, hf.trans (le_max_right _ _), hc⟩
    have dim := (oddVec_covered_one (I := I) (ι := ι) (max 1 q)).mp
      ((feasible_iff_covered f hxy (le_max_left 1 q) 1).mp ok).2
    omega
  · intro hq
    have ok : Feasible f 1 q := (feasible_iff_covered f hxy (by omega) 1).mpr
      ⟨le_rfl, (oddVec_covered_one (I := I) (ι := ι) q).mpr hq⟩
    exact le_antisymm (Nat.sInf_le ok) ((feasible_iff_covered f hxy (by omega) _).mp hmin).1

end SelectiveLookup
