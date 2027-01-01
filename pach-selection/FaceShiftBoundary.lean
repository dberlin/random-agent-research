module

public import FaceShiftIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Real Matrix Filter MeasureTheory Set
open scoped Topology

lemma shift_flux (a r : ℝ) {F D : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (D t) t)
    (hlim : Tendsto F (cocompact ℝ) (𝓝 0)) (hi : Integrable (fun t => r*(gate true (t+a)*D t))) :
    (∫ t, r*(gate true (t+a)*D t)) = r*(-F (-a)) := by
  by_cases hr : r = 0
  · simp [hr]
  have h := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr) _).mp hi
  have he : (fun t => gate true (t+a)*D t) = (Ioi (-a)).indicator D := by
    ext t
    have hh : 0 < t+a ↔ -a < t := by constructor <;> intro h' <;> linarith only [h']
    simp [gate,indicator,hh,ite_mul]
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at hlim
  rw [he,integrable_indicator_iff measurableSet_Ioi] at h
  rw [integral_const_mul,he,integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) h hlim.2]
  ring

variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] {P : Matrix κ κ ℝ}

def shiftSquare (m : κ → ℝ) (r : ℝ) (x : κ → ℝ) (i j : κ) (P : Matrix κ κ ℝ) (p : ℝ × ℝ) :=
  r*gate true (p.1+m i)*(gate true (p.2+m j)*mixed P j i (line (line x i p.1) j p.2))

lemma shift_square (m : κ → ℝ) (r : ℝ) (x : κ → ℝ) (i j : κ)
    (hp : P.PosDef) (hi : x i = 0) (hj : x j = 0) (ne : i ≠ j)
    (h : Integrable (shiftSquare m r x i j P)) :
    (∫ p, shiftSquare m r x i j P p) = r*bell P (line (line x j (-m j)) i (-m i)) := by
  let y := line x j (-m j)
  let G := fun s => -r*(gate true (s+m i)*gradient P i (line y i s))
  have he : (fun s => ∫ t, shiftSquare m r x i j P (s,t)) =ᵐ[volume] G := by
    filter_upwards [h.prod_right_ae] with s hs
    have hz : line x i s j = 0 := by simp [line,Pi.single_eq_of_ne ne.symm,hj]
    have hf := shift_flux (m j) (r*gate true (s+m i)) (second hp (line x i s) j i)
      (gradient_decay hp (line x i s) j i hz) hs
    refine hf.trans ?_
    have he' : line (line x i s) j (-m j) = line y i s := by unfold y line; abel
    rw [he']; unfold G; ring
  have hG : Integrable G := h.integral_prod_left.congr he
  have hy : y i = 0 := by simp [y,line,Pi.single_eq_of_ne ne,hi]
  refine (integral_prod _ h).trans ((integral_congr_ae he).trans ?_)
  refine (shift_flux (m i) (-r) (first hp y i) (bell_decay hp y i hy) hG).trans ?_
  exact neg_mul_neg _ _

omit [Fintype κ] [Fintype τ] [DecidableEq κ] in
lemma split_add (e : Fin 2 ⊕ τ ≃ κ) (m : κ → ℝ) (v : Fin 2 → ℝ) (w : τ → ℝ) :
    splitPair e (v,w)+m = splitPair e ((fun i => v i+m (e (.inl i))),(fun j => w j+m (e (.inr j)))) := by
  funext a
  obtain ⟨b,rfl⟩ := e.surjective a
  cases b with
  | inl b => simp only [Pi.add_apply,read_left]
  | inr b => simp only [Pi.add_apply,read_right]

theorem shift_face_nonneg (e : Fin 2 ⊕ τ ≃ κ) (hp : P.PosDef) (m : κ → ℝ) :
    0 ≤ shifted m (mixed P (e (.inl 0)) (e (.inl 1))) := by
  let i := e (.inl 0)
  let j := e (.inl 1)
  have ne : i ≠ j := by simp [i,j]
  have hs (x : κ → ℝ) : mixed P i j x = mixed P j i x := by
    have hs' : P j i = P i j := congrArg (fun M => M i j) (symmetry hp)
    rw [mixed,mixed,hs',mul_comm ((P *ᵥ x) i)]
  let f := fun x => mask true (x+m)*mixed P i j x
  have hi : Integrable f := shift_int m (mixed_integrable hp i j)
  change 0 ≤ ∫ x, f x
  rw [two_integrals e hi]
  apply integral_nonneg_of_ae
  filter_upwards [inner_int e hi] with w hw
  let z := splitPair e (0,w)
  let r := mask true (fun k => w k+m (e (.inr k)))
  have he : (fun p : ℝ × ℝ => f (splitPair e (MeasurableEquiv.finTwoArrow.symm p,w))) =
      shiftSquare m r z i j P := by
    funext p
    dsimp only [f,shiftSquare]
    rw [split_add,mask_split,hs,two_lines]
    change r*gate true (p.1+m i)*gate true (p.2+m j)*mixed P j i (line (line z i p.1) j p.2) = _
    rw [mul_assoc]
  rw [he] at hw ⊢
  rw [shift_square m r z i j hp (read_left e _ w 0) (read_left e _ w 1) ne hw]
  have hr : 0 ≤ r := Finset.prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  exact mul_nonneg hr (exp_pos _).le

end PachSelection.Orthant.Flux
