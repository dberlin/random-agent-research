module

public import FaceClippedEnergy
public import FaceRoundQuadratic

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open GramLift.Rounding Finset
variable {n q : ℕ} {F : FacetWeights n} (C : Clipped F q)
local notation "ι" => Fin (n+2)

def count := q-C.heavy.card

def start := restrictTo C.light C.a

def feasible (z : ι → ℝ) := Feasible C.count (restrictTo C.light z)

def binary (z : ι → ℝ) := C.feasible z ∧ ∀ i ∈ C.light, z i = 0 ∨ z i = 1

lemma initial (hqn : q ≤ n) : C.feasible C.a := by
  constructor
  · intro i
    exact ⟨(C.a_pos _).le,((C.mem_light i.val).mp i.property).le⟩
  have he := C.light_mass hqn
  rw [← sum_attach] at he
  exact he

lemma step_lift (z : ι → ℝ) : C.step z = liftTo C.light (restrictTo C.light z-C.start) := by
  funext i
  by_cases hi : i ∈ C.light
  · rw [step,ite_eq_left hi,lift_in _ _ _ hi]; rfl
  rw [step,ite_eq_right hi,lift_out _ _ _ hi]

def lin : (↥C.light → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, C.start i*v i
  map_add' v w := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' t v := by simp only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm t,RingHom.id_apply]

lemma delta_lin (z : ι → ℝ) : C.delta z = C.lin (restrictTo C.light z-C.start) := by
  rw [delta,← sum_attach]; rfl

lemma score_form : ∃ (L : (↥C.light → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), ∀ z,
    C.score z = quadratic (blockOf F.signedEntry C.light) L c (restrictTo C.light z) := by
  let X := blockOf F.signedEntry C.light
  have hs (i j) : X i j = X j i := F.signed_symm i.val j.val
  let L := (3:ℝ) • C.lin-(2:ℝ) • firstForm X C.start
  let c := bilinear X C.start C.start-3*C.lin C.start
  refine ⟨L,c,fun z => ?_⟩
  let v := restrictTo C.light z
  have he : form F (C.step z) (C.step z) = bilinear X (v-C.start) (v-C.start) := by
    rw [C.step_lift]
    exact lift_form F.signedEntry _ _ _
  have hl : L v = 3*C.lin v-2*bilinear X v C.start := rfl
  rw [score,variation,C.delta_lin,he]
  change 2*C.lin (v-C.start)+bilinear X (v-C.start) (v-C.start)+C.lin (v-C.start) = quadratic X L c v
  rw [quadratic,hl,map_sub,bilinear_sub,bilinear_symm hs v (v-C.start),
    bilinear_symm hs C.start (v-C.start),bilinear_sub,bilinear_sub,bilinear_symm hs C.start v]
  unfold c; ring

lemma score_round (hq : 2 ≤ q) {b P : ℝ} (hb : 0 ≤ b)
    (hX : ∀ I : Finset ι, I.card ≤ q → (∀ i ∈ I, ∀ j ∈ I, 0 ≤ F.signedEntry i j) →
      GramLift.Rounding.mass F.signedEntry I ≤ b*I.card)
    (hP : ∀ z, C.binary z → C.score z ≤ P) {y : ι → ℝ} (hy : C.feasible y) :
    C.score y ≤ P+12*b := by
  obtain ⟨L,c,he⟩ := C.score_form
  rw [he]
  refine quadratic_round hy (Nat.sub_le _ _) hq hb (fun i j => F.signed_symm i.val j.val)
    (fun i => by simp [signedEntry]) ?_ L c ?_
  · intro I hi hn
    let e : ↥C.light ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
    have hh := hX (I.map e) (by rw [card_map]; exact hi) (by
      intro i h₁ j h₂
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h₁
      obtain ⟨d,hd,rfl⟩ := mem_map.mp h₂
      exact hn _ ha _ hd)
    simp only [GramLift.Rounding.mass,sum_map,card_map] at hh
    exact hh
  intro z hz hbit
  have hu : restrictTo C.light (liftTo C.light z) = z := by
    funext i; exact lift_in _ _ _ i.property
  have hf : C.binary (liftTo C.light z) := by
    refine ⟨by rw [feasible,hu]; exact hz,fun i hi => ?_⟩
    rw [lift_in _ _ _ hi]; exact hbit _
  have hh := hP _ hf
  rwa [he,hu] at hh

end PachSelection.FacetWeights.Clipped
