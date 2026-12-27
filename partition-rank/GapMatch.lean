module

public import GapPairs
public import GapFilters

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {D : Type} [DecidableEq D] {K : Type*} [Field K] {V : Type}

def pm (x : D) (s : Finset D) : K := if x ∈ s then -1 else 1

inductive Matching (z : D → V → K) : Finset D → (V → K) → Prop
  | empty : Matching z ∅ (fun _ => 1)
  | pair {x y : D} {T : Finset D} {f : V → K} (h : Matching z T f)
      (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) :
      Matching z (insert x (insert y T)) (fun v => (z x v + z y v)*f v)

variable (z : D → V → K)

def matSpan (T : Finset D) := Submodule.span K {f | Matching z T f}

def mono (S : Finset D) (v : V) := ∏ x ∈ S, z x v

def dual (U W : Finset D) (v : V) := mono z U v + mono z W v

private theorem addPair {T : Finset D} {f : V → K} (h : f ∈ matSpan z T)
    {x y : D} (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) :
    (fun v => (z x v + z y v)*f v) ∈ matSpan z (insert x (insert y T)) := by
  induction h using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span (Matching.pair hf hx hy ne)
  | zero => simp only [Pi.zero_apply,mul_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => simp only [Pi.add_apply,mul_add]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu =>
    convert Submodule.smul_mem _ r hu using 1
    ext v; simp; ring

private theorem mono_ins {T : Finset D} {x : D} (hx : x ∉ T) (v : V) :
    mono z (insert x T) v = z x v * mono z T v := prod_insert hx

set_option maxHeartbeats 700000 in
/-- Three-term polarization. Using two letters from the first monomial and
one from the second avoids any division by the number of perfect matchings. -/
theorem dual_span (nz : (2:K) ≠ 0) (U W : Finset D) (hd : Disjoint U W)
    (size : U.card = W.card) : dual z U W ∈ matSpan z (U ∪ W) := by
  generalize en : U.card = n
  induction n using Nat.strongRecOn generalizing U W with
  | ind n ih =>
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · have e := card_eq_zero.mp size.symm
      rw [e]
      have h : (fun _ => (1:K)) ∈ matSpan z ∅ := Submodule.subset_span Matching.empty
      unfold dual mono
      simpa [Pi.add_def] using Submodule.add_mem _ h h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < W.card by rw [← size]; exact card_pos.mpr ⟨x,hx⟩)
    let A := U.erase x
    let B := W.erase y
    have xA : x ∉ A := notMem_erase _ _
    have yB : y ∉ B := notMem_erase _ _
    have ex : insert x A = U := insert_erase hx
    have ey : insert y B = W := insert_erase hy
    have dis : Disjoint (insert x A) (insert y B) := by rwa [ex,ey]
    have sz : A.card = B.card := by simp [A,B,card_erase_of_mem hx,card_erase_of_mem hy,size]
    rw [← ex,← ey]
    rcases A.eq_empty_or_nonempty with ea|⟨r,hr⟩
    · have eb : B = ∅ := card_eq_zero.mp (by rw [← sz,ea,card_empty])
      have ne : x ≠ y := fun e => disjoint_left.mp hd hx (by rw [e]; exact hy)
      rw [ea,eb]
      unfold dual mono
      simpa using addPair z (T := ∅) (f := fun _ => 1)
        (Submodule.subset_span Matching.empty) (x := x) (y := y) (by simp) (by simp) ne
    let C := A.erase r
    have er : insert r C = A := insert_erase hr
    have rC : r ∉ C := notMem_erase _ _
    rw [← er] at xA dis sz ⊢
    rw [disjoint_left] at dis
    have xy : x ≠ y := by grind
    have ry : r ≠ y := by grind
    have xr : x ≠ r := by grind
    have xC : x ∉ C := by grind
    have yC : y ∉ C := by grind
    have smaller : B.card < n := by rw [← en,← ex,← er,card_insert_of_notMem xA,sz]; omega
    rw [card_insert_of_notMem rC] at sz
    have h₁ := addPair z (ih _ smaller (insert r C) B (by rw [disjoint_left]; grind)
      (by rw [card_insert_of_notMem rC,sz]) (by rw [card_insert_of_notMem rC,sz]))
      (x := x) (y := y) (by grind) (by grind) xy
    have h₂ := addPair z (ih _ smaller (insert x C) B (by rw [disjoint_left]; grind)
      (by rw [card_insert_of_notMem xC,sz]) (by rw [card_insert_of_notMem xC,sz]))
      (x := r) (y := y) (by grind) (by grind) ry
    have h₃ := addPair z (ih _ smaller (insert y C) B (by rw [disjoint_left]; grind)
      (by rw [card_insert_of_notMem yC,sz]) (by rw [card_insert_of_notMem yC,sz]))
      (x := x) (y := r) (by grind) (by grind) xr
    have e₁ : insert x (insert y (insert r C ∪ B)) = insert x (insert r C) ∪ insert y B := by ext; simp; tauto
    have e₂ : insert r (insert y (insert x C ∪ B)) = insert x (insert r C) ∪ insert y B := by ext; simp; tauto
    have e₃ : insert x (insert r (insert y C ∪ B)) = insert x (insert r C) ∪ insert y B := by ext; simp; tauto
    rw [e₁] at h₁; rw [e₂] at h₂; rw [e₃] at h₃
    convert Submodule.smul_mem _ (2:K)⁻¹ (Submodule.sub_mem _ (Submodule.add_mem _ h₁ h₂) h₃) using 1
    ext v
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,dual,mono_ins z xA,
      mono_ins z rC,mono_ins z yB,mono_ins z (show x ∉ C by grind),mono_ins z (show y ∉ C by grind)]
    field_simp; ring

theorem middle_span (nz : (2:K) ≠ 0) (T : Finset D) (h : ℕ) (ht : T.card = 2*h) :
    (fun v => ∑ s ∈ T.powersetCard h, mono z s v) ∈ matSpan z T := by
  let S := T.powersetCard h
  have invol (s : Finset D) (hs : s ∈ S) : T \ s ∈ S := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,ht,sz]; omega⟩
  have inv (s : Finset D) (hs : s ∈ S) : T \ (T \ s) = s :=
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hs).1
  have hs (s : Finset D) (hs : s ∈ S) : dual z s (T \ s) ∈ matSpan z T := by
    have e := dual_span z nz s (T \ s) disjoint_sdiff_self_right
      ((mem_powersetCard.mp hs).2.trans (mem_powersetCard.mp (invol s hs)).2.symm)
    rwa [union_sdiff_of_subset (mem_powersetCard.mp hs).1] at e
  convert Submodule.smul_mem _ (2:K)⁻¹ (Submodule.sum_mem _ hs) using 1
  ext v
  have he : (∑ s ∈ S, mono z (T \ s) v) = ∑ s ∈ S, mono z s v := by
    exact sum_nbij' (fun s => T \ s) (fun s => T \ s) invol invol inv inv (fun _ _ => rfl)
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,dual,sum_add_distrib,he,← two_mul,
    inv_mul_cancel_left₀ nz]
  rfl

end PureWords.Gap
end
