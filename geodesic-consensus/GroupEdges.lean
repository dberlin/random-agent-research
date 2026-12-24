module

public import GroupBias
public import Band
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace GeodesicConsensus.Settings
open Finset Split Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {a H j k : ℕ}

def edgeChance (f : Word I → Bool) (k : ℕ) (i : I) : ℝ :=
  (∑ x ∈ (layer I k).filter (fun x => x i = false), (jump (f x) (f (flip x i)) : ℝ)) /
    ((Fintype.card I - 1).choose k : ℝ)

def changeChance (f : Word I → Bool) (l H : ℕ) (i : I) : ℝ :=
  (∑ h ∈ range H, edgeChance f (l+h) i) / H

private lemma increments (f : Word I → Bool) (M : Finset I) (v : k < Fintype.card I) :
    incidenceSum M f (k+1) true - incidenceSum M f k false ≤
      ((Fintype.card I - 1).choose k : ℝ) * ∑ i ∈ M, edgeChance f k i := by
  unfold incidenceSum; rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let A := (layer I k).filter fun x => x i = false
  have eq : (∑ y ∈ (layer I (k+1)).filter (fun y => y i = true), signed f y) =
      ∑ x ∈ A, signed f (flip x i) := by
    symm
    refine sum_bij (fun x _ => flip x i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      have step := ones_flip x i
      simp [h,mem_layer.mp hx] at step
      exact mem_filter.mpr ⟨mem_layer.mpr step,by simp [flip,h]⟩
    · intro x _ y _ e
      simpa only [flip_twice] using congrArg (fun w => flip w i) e
    · intro y hy
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      have step := ones_flip y i
      simp [h,mem_layer.mp hy] at step
      exact ⟨flip y i,mem_filter.mpr ⟨mem_layer.mpr (by omega),by simp [flip,h]⟩,flip_twice y i⟩
  rw [eq,← sum_sub_distrib,edgeChance]
  rw [mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos (show k ≤ Fintype.card I-1 by omega)).ne')]
  refine sum_le_sum fun x _ => ?_
  unfold signed jump
  cases f x <;> cases f (flip x i) <;> norm_num

omit [DecidableEq I] in
private lemma both (f : Word I → Bool) (M : Finset I) (k : ℕ) :
    incidenceSum M f k false = M.card * (∑ x ∈ layer I k, signed f x) - incidenceSum M f k true := by
  unfold incidenceSum
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases x i <;> simp

omit [DecidableEq I] in
private lemma ratios (lt : k < Fintype.card I) :
    ((layer I k).card : ℝ) * (1 - k/(Fintype.card I:ℝ)) = (Fintype.card I-1).choose k ∧
    ((layer I (k+1)).card : ℝ) * ((k+1:ℕ)/(Fintype.card I:ℝ)) = (Fintype.card I-1).choose k := by
  have np : (0:ℝ) < Fintype.card I := by exact_mod_cast (show 0 < Fintype.card I by omega)
  have e := Nat.add_one_mul_choose_eq (Fintype.card I-1) k
  rw [Nat.sub_add_cancel (by omega)] at e
  rw [layer_count,layer_count]
  constructor
  · rw [show 1 - k/(Fintype.card I:ℝ) = ((Fintype.card I:ℝ)-k)/Fintype.card I by rw [sub_div,div_self np.ne'],
      ← mul_div_assoc,div_eq_iff np.ne',
      ← Nat.cast_sub lt.le,mul_comm _ (Fintype.card I:ℝ)]
    exact_mod_cast (Nat.choose_succ_right_eq (Fintype.card I) k).symm.trans e.symm
  · rw [← mul_div_assoc,div_eq_iff np.ne',mul_comm _ (Fintype.card I:ℝ)]
    exact_mod_cast e.symm

/-- On a central pair of levels, the signed mean increment is paid by
actual changes and two endpoint biases. -/
theorem group_step (M : Finset I) (ne : M.Nonempty) (f : Word I → Bool)
    (size : 2 ≤ Fintype.card I) (lt : k < Fintype.card I)
    (left : Fintype.card I ≤ 4*(k+1)) (right : Fintype.card I ≤ 4*(Fintype.card I-k)) :
    M.card * (layerMean (k+1) (signed f) - layerMean k (signed f)) ≤
      (∑ i ∈ M, edgeChance f k i) + 4 * √(M.card:ℝ) := by
  let D : ℝ := (Fintype.card I-1).choose k
  have dp : 0 < D := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have np : (0:ℝ) < Fintype.card I := by exact_mod_cast (show 0 < Fintype.card I by omega)
  obtain ⟨a,b⟩ := ratios lt
  have small (n : ℕ) (p : ℝ) (e : (layer I n).card * p = D) (h : 1 ≤ 4*p) :
      (layer I n).card * √(M.card:ℝ) / 2 ≤ D * (2 * √(M.card:ℝ)) := by
    rw [← e]; nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (layer I n).card * √(M.card:ℝ) by positivity)]
  have lo := small k _ a (by
    have y : (Fintype.card I:ℝ) ≤ 4*(Fintype.card I-(k:ℝ)) := by
      rw [← Nat.cast_sub lt.le]; exact_mod_cast right
    field_simp; linarith)
  have hi := small (k+1) _ b (by field_simp; exact_mod_cast left)
  have convert (n : ℕ) (hn : n ≤ Fintype.card I) (p : ℝ) (e : (layer I n).card * p = D) :
      D * (M.card * layerMean n (signed f)) = M.card * p * (∑ x ∈ layer I n, signed f x) := by
    have pos : (0:ℝ) < (layer I n).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty hn))
    rw [← e,layerMean]; field_simp
  have step := increments f M lt
  rw [both] at step
  have bot := endpoint_bias M ne f k size lt.le
  have top := endpoint_bias M ne f (k+1) size lt
  apply le_of_mul_le_mul_left _ dp
  rw [mul_sub,mul_sub,convert (k+1) lt _ b,convert k lt.le _ a]
  simp only [div_eq_mul_inv] at bot top ⊢
  unfold D at *
  linarith only [bot,top,step,lo,hi]

omit [DecidableEq I] in
private lemma fixed (f : Word I → Bool) (k : ℕ) (hk : k ≤ Fintype.card I) (b : Bool)
    (same : ∀ x, ones x = k → f x = b) : layerMean k (signed f) = if b then 1/2 else -1/2 := by
  have pos : (0:ℝ) < (layer I k).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty hk))
  rw [layerMean,div_eq_iff pos.ne',mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [signed,same x (mem_layer.mp hx)]

/-- The buffer plus its distinguished site has 2a+1 positions. For each
site take the same uniform mixture over H levels, with that site absent. -/
theorem rare_sites (f : Word I → Bool) (size : Fintype.card I = 2*a+1)
    (width : 2 ≤ H) (room : 2*H ≤ a) (offset : j+2 ≤ H)
    (start : ∀ x, ones x = a-j-1 → f x = false)
    (stop : ∀ x, ones x = a-j-1+H → f x = true) :
    ((univ.filter fun i => 2*(H:ℝ)*changeChance f (a-j-1) H i < 1).card : ℝ) < 64*(H:ℝ)^2 := by
  let l := a-j-1
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  apply exceptional _ _ (by exact_mod_cast (show 1 ≤ H by omega))
  intro M _ ne
  let u := fun h => layerMean (l+h) (signed f) + 1/2
  let gain := fun h => ∑ i ∈ M, edgeChance f (l+h) i
  have first : u 0 = 0 := by
    unfold u; rw [add_zero,fixed f l (by omega) false start]; norm_num
  have last : u H = 1 := by
    unfold u; rw [fixed f (l+H) (by omega) true stop]; norm_num
  have h := telescope M.card H u gain first last (by
    intro h hh
    unfold u gain; rw [← add_assoc,add_sub_add_right_eq_sub]
    exact group_step M ne f (by omega) (by omega) (by omega) (by omega))
  unfold gain at h
  simp only [changeChance,← sum_div,mul_div_cancel₀ _ hp.ne']
  rw [sum_comm] at h
  exact h

end
end GeodesicConsensus.Settings
