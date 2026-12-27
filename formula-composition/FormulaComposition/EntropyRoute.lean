module

public import FormulaComposition.EntropyPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β ι : Type} [Fintype ι] [Nonempty ι]
    {s : Finset Ω} {X Y : Ω → Row ι} {C A : Ω → Mask ι} {T : Ω → Data ι}
    {U W V : Ω → Part ι}

def cheap (s : Finset Ω) (f : Ω → α) (X : Ω → Row ι) := cost s f X ≤ volume s ι / 10^30

omit [Nonempty ι] in
theorem cheap.mono {f : Ω → α} {g : Ω → β} (h : cheap s f X) (hg : Knows s g f) :
    cheap s g X := (cost_mono hg X).trans h

omit [Nonempty ι] in
theorem cheap.left {f : Ω → α} (h : cheap s f X) (g : Ω → β) : cheap s (join f g) X :=
  h.mono (fun _ _ _ _ he => congrArg Prod.fst he)

omit [Nonempty ι] in
theorem cheap.right {f : Ω → α} (h : cheap s f X) (g : Ω → β) : cheap s (join g f) X :=
  h.mono (fun _ _ _ _ he => congrArg Prod.snd he)

theorem cheap_line (h : Large ι) (T : α → Data ι) {f : Ω → α}
    (ht : ∀ x ∈ s, Recover (T (f x)) (X x) (1/10^40)) : cheap s f X := by
  unfold cheap
  exact (recover_cost s f X h T ht).trans (by linarith [volume_nn s ι])

theorem cheap_cert (h : Large ι) {n : ℕ} (hn : 10^50 ≤ n) (hn' : n ≤ 10^300)
    (hc : ∀ x ∈ s, Cert (C x) (X x) (U x) n) (hu : ∀ x ∈ s, Spans (U x)) : cheap s C X := by
  have hi := choose_line s U X h (fun u p i => (u i).getD p.2) (ε := 1/10^34) (by
    intro x hx
    refine ⟨(Classical.arbitrary ι,false),(prob_mono ?_).trans (hu x hx)⟩
    intro i hi
    cases he : U x i with
    | none => rfl
    | some v => exact (hi (by simp [he,(hc x hx).accurate i v he])).elim)
  unfold cheap
  linarith [cost_chain s C U X,cert_price s C X U hn hn' h hc,volume_nn s ι]

theorem under_300 {n : ℕ} (hn : n ≤ 300) : (10:ℕ)^n ≤ 10^300 :=
  pow_le_pow_right₀ (by norm_num) hn

theorem cheap_ground (h : Large ι) (hc : ∀ x ∈ s, Ground (C x) (X x) (U x))
    (hu : ∀ x ∈ s, Spans (U x)) : cheap s C X :=
  cheap_cert h (n := 10^220) (by norm_num) (under_300 (by norm_num)) (fun x hx => (hc x hx).1) hu

theorem cheap_below (h : Large ι) (ha : ∀ x ∈ s, Below (A x) (X x) (W x) (V x))
    (hv : ∀ x ∈ s, Spans (V x)) : cheap s A X :=
  cheap_cert h (n := 10^95) (by norm_num) (under_300 (by norm_num)) (fun x hx => (ha x hx).1) hv

theorem cheap_masked (h : Large ι) (hc : ∀ x ∈ s, Ground (C x) (Y x) (W x))
    (ht : ∀ x ∈ s, MaskLine (W x) (T x) (Y x)) : cheap s (join C T) Y := by
  let D (p : Part ι × Data ι) (q : ι × Bool) (i : ι) := (p.1 i).getD (line p.2 q.1 q.2 i)
  have hi := choose_line s (join W T) Y h D (ε := 1/10^40) (by
    intro x hx
    obtain ⟨j,b,hj⟩ := ht x hx
    refine ⟨(j,b),(prob_mono ?_).trans hj⟩
    intro i hi
    cases he : W x i with
    | none => exact ⟨rfl,by simpa [D,join,he] using hi⟩
    | some v => exact (hi (by simp [D,join,he,(hc x hx).1.accurate i v he])).elim)
  have hh : Knows s (join (join C T) W) (join W T) := by
    intro x _ y _; simp [join]; grind
  have hm : Knows s (join C T) C := fun _ _ _ _ e => congrArg Prod.fst e
  have hp := cert_price s C Y W (n := 10^220) (by norm_num) (under_300 (by norm_num)) h (fun x hx => (hc x hx).1)
  unfold cheap
  linarith [cost_chain s (join C T) (join W T) Y,cost_out hh,cost_mono hm W,volume_nn s ι]

theorem turn {f : Ω → α} {g : Ω → β} (h : Knows s (join f g) id) : Knows s (join g f) id := by
  intro x hx y hy e
  exact h x hx y hy (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

omit [Nonempty ι] in
theorem row_floor (h : Knows s (join X Y) id) : total s ≤ H s X + volume s ι * log 2 := by
  have hh := sum_le_sum (s := univ) (fun i _ => bit_bound s (fun x => Y x i))
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  unfold volume; linarith [H_pi s Y,h.inj,subadd s X Y]

omit [Nonempty ι] in
theorem full_floor {f : Ω → α} (h : Knows s (join X Y) id) (hX : cheap s f X) (hY : cheap s f Y) :
    total s ≤ H s f + 2 * volume s ι / 10^30 := by
  unfold cheap at *; linarith [cost_total h f]

omit [Nonempty ι] in
theorem joint_floor {f : Ω → α} {g : Ω → β} (h : Knows s (join X Y) id)
    (hX : cheap s f X) (hY : cheap s g Y) :
    total s ≤ H s f + H s g + 2 * volume s ι / 10^30 := by
  linarith [full_floor h (hX.left g) (hY.right f),subadd s f g]

omit [Nonempty ι] in
theorem repeat_floor {f : Ω → α} {g : Ω → β} (h : Knows s (join X Y) id)
    (hf : cheap s f X) (hg : cheap s g X) (hj : cheap s (join f g) Y) :
    2 * total s ≤ H s f + H s g + volume s ι * log 2 + 3 * volume s ι / 10^30 := by
  unfold cheap at *; linarith [cost_pair h f g,row_floor h]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.cheap_masked
#print axioms FormulaComposition.Entropy.repeat_floor
