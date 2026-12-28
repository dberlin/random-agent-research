module

public import PowerTrialClass
public import PowerCoreWeighted

/-! Instantiate the two printed caps on an attained test within the
current availability. These are local maxima, not the initial budget. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset ListPack

variable {I J K L F : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)
  (T : (∀ j, Y j) → (∀ i, X i) → F) (c : I → K)
  (D : ∀ i, Finset (X i)) {E u ε h : ℝ}

def listCap (u ε A : ℝ) (k : ℕ) :=
  ⌈(u+1)*((k : ℝ)+1)^(1/u)/2*((k : ℝ)+1)*A/ε⌉₊

theorem trial_exists (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (hu : 1 ≤ u) (hE : 0 ≤ E) (he : 0 < ε) (he' : ε < 1) (hh : 0 < h) :
    let s := 1+1/u
    let A := trialMaximum H G C a b T s (weight E) D
    Nonempty (TrialData H G C a b T c s E h ε D (listCap u ε A (Fintype.card I))) := by
  have hs : 1 < 1+1/u := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hp : 0 < weight E := by unfold weight; positivity
  have hl : weight E ≤ 1 := (div_le_one (by positivity : 0 < 16*(1+E))).mpr (by linarith)
  obtain ⟨S,Q,ok,eq⟩ := trial_max_attained H G C a b T (1+1/u) (weight E) D
  have box : AxesAt (1+1/u) (multiplier (weight E))
      (fun _ : Unit => pack (subfamily T S Q)) ε
      (listCap u ε (weighted (1+1/u) (weight E) (subfamily T S Q)) (Fintype.card I)) :=
    weighted_list_core hu hp hl (pack (subfamily T S Q)) he he'
  rw [eq] at box
  obtain ⟨U,P,test,_,_,small,short,near⟩ := ok.core T hs hp box
  rw [eq] at near
  obtain ⟨d,z,p,opt,_⟩ := test.select hs hp hh c proper T
  exact ⟨⟨U,P,test,small,short,near,d,z,opt,p⟩⟩

theorem trial_quadratic [Nonempty I] (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (hE : 0 ≤ E) (t : ℕ) :
    let k := (Fintype.card I : ℝ)
    let δ := 1/(64*k*((t : ℝ)+1))
    let A := trialMaximum H G C a b T 2 (weight E) D
    Nonempty (TrialData H G C a b T c 2 E (1/(4*k)) δ D ⌈(k+1)^2*A/δ⌉₊) := by
  let k := (Fintype.card I : ℝ)
  let δ := 1/(64*k*((t : ℝ)+1))
  have kp : 0 < k := by unfold k; positivity
  have hp : 0 < weight E := by unfold weight; positivity
  have hl : weight E ≤ 1 := (div_le_one (by positivity : 0 < 16*(1+E))).mpr (by linarith)
  obtain ⟨S,Q,ok,eq⟩ := trial_max_attained H G C a b T 2 (weight E) D
  have box : AxesAt 2 (multiplier (weight E))
      (fun _ : Unit => pack (subfamily T S Q)) δ
      ⌈(k+1)^2*weighted 2 (weight E) (subfamily T S Q)/δ⌉₊ :=
    quadratic_list_core hp hl (pack (subfamily T S Q)) t
  rw [eq] at box
  obtain ⟨U,P,test,_,_,small,short,near⟩ := ok.core T (by norm_num) hp box
  rw [eq] at near
  obtain ⟨d,z,p,opt,_⟩ := test.select (by norm_num : (1:ℝ) < 2) hp
    (show 0 < 1/(4*k) by positivity) c proper T
  exact ⟨⟨U,P,test,small,short,near,d,z,opt,p⟩⟩

#print axioms trial_exists
#print axioms trial_quadratic
end SliceCore.TensorTransport.Power.Passive
