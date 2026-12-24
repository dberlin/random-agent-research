module

public import Fair
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def ones (x : Word J) := ∑ j, (x j).toNat

def layer (J : Type) [Fintype J] (w : ℕ) : Finset (Word J) := univ.filter fun x => ones x = w

def layerMean (w : ℕ) (g : Word J → ℝ) := (∑ x ∈ layer J w, g x)/(layer J w).card

@[simp] lemma mem_layer {w : ℕ} {x : Word J} : x ∈ layer J w ↔ ones x = w := by simp [layer]

lemma ones_card (x : Word J) : ones x = Fintype.card {j // x j = true} := by
  have eq (j) : (x j).toNat = if x j = true then 1 else 0 := by cases x j <;> rfl
  rw [Fintype.card_subtype,ones]
  simp_rw [eq,← sum_filter]; simp

lemma permuted_word {x y : Word J} (eq : ones x = ones y) :
    ∃ σ : Equiv.Perm J, x ∘ σ = y := by
  rw [ones_card,ones_card] at eq
  let onTrue := Fintype.equivOfCardEq eq.symm
  let onFalse : {j // ¬y j = true} ≃ {j // ¬x j = true} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,eq])
  let cut := Equiv.sumCompl (fun j => y j = true)
  let join := Equiv.sumCompl (fun j => x j = true)
  refine ⟨cut.symm.trans ((Equiv.sumCongr onTrue onFalse).trans join),?_⟩
  funext j
  obtain ⟨a,rfl⟩ := cut.surjective j
  rw [Function.comp_apply,Equiv.trans_apply,cut.symm_apply_apply,Equiv.trans_apply]
  cases a with
  | inl z => exact (onTrue z).property.trans z.property.symm
  | inr z => exact (Bool.eq_false_iff.mpr (onFalse z).property).trans (Bool.eq_false_iff.mpr z.property).symm

variable [DecidableEq J]

def orbitSum (g : Word J → ℝ) (x : Word J) := ∑ σ : Equiv.Perm J, g (x ∘ σ)

lemma same_orbit (g : Word J → ℝ) {x y : Word J} (eq : ones x = ones y) :
    orbitSum g x = orbitSum g y := by
  obtain ⟨σ,rfl⟩ := permuted_word eq
  let shift : Equiv.Perm (Equiv.Perm J) :=
    ⟨fun τ => τ.trans σ,fun τ => τ.trans σ.symm,
      fun τ => by ext j; simp,fun τ => by ext j; simp⟩
  exact (Equiv.sum_comp shift (fun τ => g (x ∘ τ))).symm

omit [DecidableEq J] in
lemma layer_invariant (w : ℕ) (g : Word J → ℝ) (σ : Equiv.Perm J) :
    ∑ x ∈ layer J w, g (x ∘ σ) = ∑ x ∈ layer J w, g x := by
  refine sum_bij (fun x _ => x ∘ σ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_layer.mpr ((Equiv.sum_comp σ (fun j => (x j).toNat)).trans (mem_layer.mp hx))
  · intro x _ y _ eq; exact funext fun j => by simpa using congrFun eq (σ.symm j)
  · intro y hy
    refine ⟨y ∘ σ.symm,mem_layer.mpr ?_,by funext j; simp⟩
    exact (Equiv.sum_comp σ.symm (fun j => (y j).toNat)).trans (mem_layer.mp hy)

lemma orbit_identity (g : Word J → ℝ) {x : Word J} {w : ℕ} (hx : ones x = w) :
    orbitSum g x = Fintype.card (Equiv.Perm J)*layerMean w g := by
  have pos : (0:ℝ) < (layer J w).card := by
    exact_mod_cast card_pos.mpr (show (layer J w).Nonempty from ⟨x,mem_layer.mpr hx⟩)
  have total : (layer J w).card * orbitSum g x = Fintype.card (Equiv.Perm J) * (∑ z ∈ layer J w, g z) := by
    calc
      _ = ∑ z ∈ layer J w, orbitSum g z := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun z hz => same_orbit g (hx.trans (mem_layer.mp hz).symm)
      _ = _ := by unfold orbitSum; rw [sum_comm]; simp_rw [layer_invariant]; simp
  unfold layerMean; rw [← mul_div_assoc,eq_div_iff pos.ne',mul_comm]; exact total

/-- The sign chart need not be injective or give the same majority colour
after each permutation. It suffices that all words have the same weight. -/
theorem layer_transfer [DecidableEq I] (orig : Word I → Word J) {w : ℕ} (weight : ∀ x, ones (orig x) = w)
    (g : Word J → ℝ) {c : ℝ} (each : ∀ σ : Equiv.Perm J, fair (fun x => g (orig x ∘ σ)) < c) :
    layerMean w g < c := by
  have p : (0:ℝ) < Fintype.card (Equiv.Perm J) := by positivity
  apply lt_of_mul_lt_mul_left _ p.le
  calc
    _ = ∑ σ : Equiv.Perm J, fair (fun x => g (orig x ∘ σ)) := by
      rw [fair_sum _ (fun (σ : Equiv.Perm J) x => g (orig x ∘ σ))]
      change _ = fair (fun x => orbitSum g (orig x))
      simp_rw [fun x => orbit_identity g (weight x),fair_const]
    _ < ∑ _σ : Equiv.Perm J, c := sum_lt_sum_of_nonempty univ_nonempty fun σ _ => each σ
    _ = _ := by simp

end
end GeodesicConsensus
