import CutGap
import Halve
import StabilizeSlice
import InitialMask

/-! One round on the original column set, with both types of restrictions
and the permanent exclusion state transported to the next slice. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n s : ℕ}

/-- The fixed data of the iteration. All dimensional and mass parameters
are counts except for the sparse-fiber density `α`. -/
structure ColumnData (n s : ℕ) where
  Y : Finset (Cube n)
  K : Fin s → Space n
  a : Fin s → Cube n
  α : ℝ
  budget : ℝ
  τ : ℝ
  penalty : ℝ
  positive : 0 < α
  threshold : 0 < τ
  cutoff : α * budget = 2 * τ
  rate : 0 ≤ penalty

namespace ColumnData
variable (D : ColumnData n s)

def test (i : Fin s) (y : Cube n) := accepts D.Y (D.K i) D.τ (y + D.a i)

def Live (k w M e : ℕ) : Prop :=
  ∃ (h : Cube n → ℝ) (A : Cube n →ₗ[ZMod 2] Cube n) (b : Cube n)
      (W : Space n) (I : Finset (Fin s)) (E : Finset (Cube n)),
    sp h = k ∧ LinearMap.range A = perp W ∧
    CutState D.Y D.K D.a D.α D.budget W b I E ∧
    D.penalty * e ≤ potential D.Y W - potential D.Y ⊥ ∧
    (∀ i ∈ I, dim ((D.K i).map (tr A)) ≤ w) ∧
    ∀ i ∈ I, sp (h * (fun x => D.test i (A x+b))) ≤ M

lemma test_constant (A : Cube n →ₗ[ZMod 2] Cube n) (b : Cube n) (i : Fin s)
    (x y : Cube n) (he : x+y ∈ perp ((D.K i).map (tr A))) :
    D.test i (A x+b) = D.test i (A y+b) := by
  rw [perp_map,Submodule.mem_comap,map_add] at he
  apply accepts_depends
  rwa [add_add_add_comm,add_self_cube,add_zero,add_add_add_comm,add_self_cube,add_zero]

private lemma price_pull (h : Cube n → ℝ) (A L : Cube n →ₗ[ZMod 2] Cube n)
    (b c : Cube n) (i : Fin s) :
    sp ((fun x => h (L x+c)) * (fun x => D.test i (A.comp L x+(A c+b)))) ≤
      sp (h * (fun x => D.test i (A x+b))) := by
  simpa only [Pi.mul_apply,LinearMap.comp_apply,map_add,add_assoc] using!
    sp_affine (h * (fun x => D.test i (A x+b))) L c

/-- Only numerical bounds on the two choices of bit counts are inputs.
The stop case accounts for hash losses without introducing an artificial
nonzero label. -/
theorem step {k w M e : ℕ} (live : D.Live k w M e) (a r : ℕ)
    (hash : (5 * D.penalty * w / (2 * D.τ))^2 ≤ 2^a)
    (wide : ∀ t : ℕ, t*w ≤ 2*(r+w) → 2^(t*a) * (2*k) ≤ 2^r) :
    ∃ t e' k' : ℕ, t*w ≤ 2*(r+w) ∧ e ≤ e' ∧ k' ≤ k ∧
      k ≤ 4^(e'-e+t*a) * k' ∧ D.penalty * e' ≤ -potential D.Y ⊥ ∧
      (k' ≤ (1 + 2^w * (2*(t*w))) * M ∨
       D.Live k' (w/2) ((1 + 2^w * (2*(t*w))) * M) e') := by
  classical
  obtain ⟨h,A,b,W,I,E,rfl,ran,st,paid,width,price⟩ := live
  obtain ⟨J,le,pay,stable⟩ := stabilize_budget D.Y W e D.penalty paid
  obtain ⟨P,p,range,keep⟩ := stabilize_slice h A W J ran le
  let H := fun x => h (P x+p)
  let L := A.comp P
  let z := A p+b
  let e' := e+(dim J - dim W)
  have budget : D.penalty * e' ≤ -potential D.Y ⊥ :=
    (pay J le_rfl).trans (by linarith only [potential_nonpos D.Y J])
  have here : z+b ∈ perp W := by rw [← ran]; exact ⟨p,by simp [z,add_assoc,add_self_cube]⟩
  obtain ⟨R,F,sub,_,cut,retained⟩ := (st.restrict le here).cut D.positive
  let V := fun i : R => (D.K i).map (tr L)
  let T := fun (i : R) x => D.test i (L x+z)
  have wd (i : R) : dim (V i) ≤ w := (shrink_width A P _).trans (width i (sub i.property))
  have listed (i : R) : ∃ B : Finset (Cube (dim (V i))),
      (∀ x, T i x ≠ 1 → tr (inc (V i)) x ∈ B) ∧ B.card^2 ≤ 2^a := by
    have eq : dim (perp J) - dim (perp J ⊓ perp (D.K i)) = dim (V i) := by
      have hm := dim_mod (perp J) (perp (D.K i))
      rw [← perp_inf] at hm
      have he : dim (perp (D.K i)) + dim (V i) = dim (perp (J ⊓ D.K i)) :=
        residual_dim J _ L range
      omega
    have mass := retained i i.property
    rw [eq,mul_right_comm,D.cutoff] at mass
    obtain ⟨B,hb,sz⟩ := bad_answers D.Y J (D.K i) L range (z+D.a i) D.threshold (stable _) mass
    refine ⟨B,fun x hx => hb _ (by simpa only [T,test,add_assoc] using hx),?_⟩
    have upper : (B.card : ℝ) ≤ 5 * D.penalty * w / (2 * D.τ) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) D.threshold),mul_comm]
      exact sz.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wd i))
        (mul_nonneg (by norm_num) D.rate))
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg B.card) upper 2).trans hash
  choose B bad size using listed
  have shrinks : sp H ≤ sp h := sp_affine h P p
  have threshold (t : ℕ) (ht : t*w ≤ 2*(r+w)) : 2^(t*a) * (2 * sp H) ≤ 2^r :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ shrinks)).trans (wide t ht)
  obtain ⟨t,count,result⟩ := halve H T V B a r wd (fun i => D.test_constant L z i)
    bad size (fun i => (D.price_pull h A P b p i).trans (price _ (sub i.property))) threshold
  have lower (j : ℕ) (hj : sp H ≤ 4^(t*a)*j) : sp h ≤ 4^(e'-e+t*a) * j := by
    dsimp only [e']; rw [Nat.add_sub_cancel_left,pow_add,mul_assoc]
    exact keep.trans (Nat.mul_le_mul_left _ hj)
  rcases result with stop|⟨g,Q,c,high,low,rest⟩
  · let m := (1+2^w*(2*(t*w)))*M
    have cheap : 2*(t*w)*M ≤ m := Nat.mul_le_mul_right _
      (by have := Nat.le_mul_of_pos_left (2*(t*w)) (by positivity : 0 < 2^w); omega)
    refine ⟨t,e',min (sp H) m,count,Nat.le_add_right _ _,(min_le_left _ _).trans shrinks,
      lower _ ?_,budget,Or.inl (min_le_right _ _)⟩
    rcases le_total (sp H) m with he|he
    · rw [min_eq_left he]; exact Nat.le_mul_of_pos_left _ (by positivity)
    · rw [min_eq_right he]; exact stop.trans (Nat.mul_le_mul_left _ cheap)
  let U := perp (LinearMap.range (L.comp Q))
  have ju : J ≤ U := by
    have hsub : LinearMap.range (L.comp Q) ≤ perp J := by
      rw [← range]; rintro _ ⟨x,rfl⟩; exact ⟨Q x,rfl⟩
    simpa only [perp_perp] using perp_anti hsub
  have base : L c+z+z ∈ perp J := by rw [add_assoc,add_self_cube,add_zero,← range]; exact ⟨c,rfl⟩
  refine ⟨t,e',sp g,count,Nat.le_add_right _ _,high.trans shrinks,lower _ low,budget,
    Or.inr ⟨g,L.comp Q,L c+z,U,R,F,rfl,(perp_perp _).symm,cut.restrict ju base,pay U ju,?_,?_⟩⟩
  · intro i hi
    rw [scope_comp]
    exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by
      rw [mul_comm]; exact (rest ⟨i,hi⟩).1)
  · intro i hi
    simpa only [T,LinearMap.comp_apply,map_add,add_assoc] using (rest ⟨i,hi⟩).2.2

end ColumnData
end
end AffineCoverRank.Flats
