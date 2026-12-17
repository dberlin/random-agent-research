module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace CubeInteractions
open Finset
open scoped Classical

abbrev Vec (r : ℕ) := Option (Fin r) → ℝ
variable {I : Type} [DecidableEq I] {r : ℕ}

/-- Every input, not just every distinct image, wins a strict linear comparison. -/
def Exposed (F : Finset I → Vec r) : Prop :=
  ∀ x, ∃ L : Vec r →ₗ[ℝ] ℝ, ∀ y, y ≠ x → L (F x) < L (F y)

/-- Outside the budget graph every mixed discrete difference vanishes. -/
def Respects (F : Finset I → Vec r) (G : I → I → Prop) : Prop :=
  ∀ i j, i ≠ j → ¬G i j → ∀ x : Finset I, i ∉ x → j ∉ x →
    F (insert i (insert j x)) - F (insert j x) = F (insert i x) - F x

variable {F : Finset I → Vec r} {G : I → I → Prop}

theorem marginal (h : Respects F G) (i : I) (x : Finset I) (hi : i ∉ x)
    (hx : ∀ j ∈ x, ¬G i j) : F (insert i x) - F x = F {i} - F ∅ := by
  induction x using Finset.induction_on with
  | empty => rfl
  | @insert j x hj ih =>
    simp only [mem_insert, not_or] at hi
    rw [h i j hi.1 (hx j (mem_insert_self ..)) x hi.2 hj]
    exact ih hi.2 (fun k hk => hx k (mem_insert_of_mem hk))

/-- All three choices in a triangular factor must be selectable with any prescribed
    signs on the other factors. This rules out a dependence even modulo the latter. -/
private theorem triangle {T : Type} [Fintype T] (v : T → Vec r) (A B : Vec r)
    (select : ∀ c : T → ℝ, ∀ z ∈ ({0,A,B} : Set (Vec r)),
      ∃ L : Vec r →ₗ[ℝ] ℝ, (∀ i, c i ≠ 0 → 0 < c i * L (v i)) ∧
        (z = 0 → 0 < L A ∧ 0 < L B) ∧
        (z = A → L A < 0 ∧ L A < L B) ∧
        (z = B → L B < 0 ∧ L B < L A)) :
    Fintype.card T + 2 ≤ r + 1 := by
  let W : Option (Option T) → Vec r := fun j => j.elim A (fun k => k.elim B v)
  have lin : LinearIndependent ℝ W := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let c (i : T) := g (some (some i))
    let u := g none
    let w := g (some none)
    have eqn (L : Vec r →ₗ[ℝ] ℝ) :
        (∑ i, c i * L (v i)) + u * L A + w * L B = 0 := by
      have e := congrArg L hg
      simp [W, Fintype.sum_option, map_sum, smul_eq_mul] at e
      unfold c u w
      linarith
    have pair (a b : ℝ) : ∃ z ∈ ({0,A,B} : Set (Vec r)), ∃ s : ℝ, s ≠ 0 ∧
        ∀ L : Vec r →ₗ[ℝ] ℝ, (z = 0 → 0 < L A ∧ 0 < L B) →
          (z = A → L A < 0 ∧ L A < L B) → (z = B → L B < 0 ∧ L B < L A) →
          0 ≤ s * (a * L A + b * L B) ∧ (s * (a * L A + b * L B) = 0 → a = 0 ∧ b = 0) := by
      have pos (x y p q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) (hq : 0 < q) :
          0 ≤ x*p + y*q ∧ (x*p + y*q = 0 → x = 0 ∧ y = 0) := by
        have h₁ := mul_nonneg hx hp.le
        have h₂ := mul_nonneg hy hq.le
        refine ⟨add_nonneg h₁ h₂, fun e => ⟨?_,?_⟩⟩
        · exact (mul_eq_zero.mp (show x*p = 0 by linarith)).resolve_right hp.ne'
        · exact (mul_eq_zero.mp (show y*q = 0 by linarith)).resolve_right hq.ne'
      rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
      · refine ⟨0, by simp, 1, one_ne_zero, fun L h _ _ => ?_⟩
        simpa using pos a b _ _ ha hb (h rfl).1 (h rfl).2
      · rcases le_total 0 (a+b) with hab|hab
        · refine ⟨A, by simp, -1, by norm_num, fun L _ h _ => ?_⟩
          obtain ⟨p,q⟩ := h rfl
          obtain ⟨m,n⟩ := pos (a+b) (-b) (-L A) (L B-L A) hab (by linarith) (by linarith) (by linarith)
          exact ⟨by linarith, fun e => by obtain ⟨_,_⟩ := n (by linarith); constructor <;> linarith⟩
        · refine ⟨B, by simp, 1, one_ne_zero, fun L _ _ h => ?_⟩
          obtain ⟨p,q⟩ := h rfl
          obtain ⟨m,n⟩ := pos (-(a+b)) a (-L B) (L A-L B) (by linarith) ha (by linarith) (by linarith)
          exact ⟨by linarith, fun e => by obtain ⟨_,_⟩ := n (by linarith); constructor <;> linarith⟩
      · rcases le_total 0 (a+b) with hab|hab
        · refine ⟨B, by simp, -1, by norm_num, fun L _ _ h => ?_⟩
          obtain ⟨p,q⟩ := h rfl
          obtain ⟨m,n⟩ := pos (a+b) (-a) (-L B) (L A-L B) hab (by linarith) (by linarith) (by linarith)
          exact ⟨by linarith, fun e => by obtain ⟨_,_⟩ := n (by linarith); constructor <;> linarith⟩
        · refine ⟨A, by simp, 1, one_ne_zero, fun L _ h _ => ?_⟩
          obtain ⟨p,q⟩ := h rfl
          obtain ⟨m,n⟩ := pos (-(a+b)) b (-L A) (L B-L A) (by linarith) hb (by linarith) (by linarith)
          exact ⟨by linarith, fun e => by obtain ⟨_,_⟩ := n (by linarith); constructor <;> linarith⟩
      · refine ⟨0, by simp, -1, by norm_num, fun L h _ _ => ?_⟩
        obtain ⟨m,n⟩ := pos (-a) (-b) _ _ (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (h rfl).1 (h rfl).2
        exact ⟨by linarith, fun e => by obtain ⟨_,_⟩ := n (by linarith); constructor <;> linarith⟩
    obtain ⟨z,hz,s,hs,price⟩ := pair u w
    obtain ⟨L,sign,h₀,h₁,h₂⟩ := select (fun i => s*c i) z hz
    obtain ⟨hp,he⟩ := price L h₀ h₁ h₂
    have hn (i : T) (_ : i ∈ (univ : Finset T)) : 0 ≤ s*c i * L (v i) := by
      by_cases h : s*c i = 0
      · simp [h]
      · exact (sign i h).le
    have e : ∑ i, s*c i * L (v i) = -(s * (u * L A + w * L B)) := by
      simp_rw [mul_assoc s, ← mul_sum]
      rw [show ∑ i, c i * L (v i) = -(u * L A + w * L B) by linarith [eqn L], mul_neg]
    have hsum := sum_nonneg hn
    obtain ⟨hu,hw⟩ := he (by linarith)
    rintro (_|(_|i))
    · exact hu
    · exact hw
    · by_contra h
      have hpos := sign i (mul_ne_zero hs h)
      have := single_le_sum hn (mem_univ i)
      linarith
  simpa [Module.finrank_pi, Vec, add_assoc] using lin.fintype_card_le_finrank

/-- Two exceptional coordinates plus mutually independent, isolated coordinates. -/
theorem obstruction (hF : Exposed F) (h : Respects F G) (sym : ∀ i j, G i j → G j i)
    (S : Finset I) (a b : I) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    (free : ∀ i ∈ S, ∀ j ∈ S, ¬G i j) (na : ∀ i ∈ S, ¬G a i) (nb : ∀ i ∈ S, ¬G b i) :
    S.card + 2 ≤ r + 1 := by
  let D (i : I) := F {i} - F ∅
  have inj : Function.Injective F := by
    intro x y e
    by_contra ne
    obtain ⟨L,hL⟩ := hF x
    exact (hL y (Ne.symm ne)).ne (congrArg L e)
  have az : D a ≠ 0 := sub_ne_zero.mpr (inj.ne (by simp))
  have bz : D b ≠ 0 := sub_ne_zero.mpr (inj.ne (by simp))
  have ab : D a ≠ D b := fun e => hab (singleton_inj.mp (inj (sub_left_inj.mp e)))
  rw [← Fintype.card_coe]
  apply triangle (fun i : ↥S => D i) (D a) (D b)
  intro c z hz
  let X := (univ.filter fun i : ↥S => c i < 0).image Subtype.val
  have sub : X ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have mem (i : ↥S) : i.val ∈ X ↔ c i < 0 := by simp [X]
  have ax : a ∉ X := fun h' => ha (sub h')
  have bx : b ∉ X := fun h' => hb (sub h')
  have ea : F (insert a X) - F X = D a := marginal h a X ax (fun j hj => na j (sub hj))
  have eb : F (insert b X) - F X = D b := marginal h b X bx (fun j hj => nb j (sub hj))
  have aux (Y : Finset I) (equiv : ∀ i : ↥S, i.val ∈ Y ↔ c i < 0)
      (ok : ∀ i ∈ S, ∀ j ∈ Y, ¬G i j) (L : Vec r →ₗ[ℝ] ℝ)
      (hl : ∀ y, y ≠ Y → L (F Y) < L (F y)) (i : ↥S) (hi : c i ≠ 0) : 0 < c i * L (D i) := by
    rcases lt_or_gt_of_ne hi with hn|hp
    · have hy := (equiv i).mpr hn
      have e := marginal h i (Y.erase i.val) (notMem_erase _ _)
        (fun j hj => ok i i.property j (mem_of_mem_erase hj))
      rw [insert_erase hy] at e
      have l := hl (Y.erase i.val) (fun e => notMem_erase i.val Y (e.symm ▸ hy))
      exact mul_pos_of_neg_of_neg hn (by unfold D; rw [← e, map_sub]; linarith)
    · have hy : i.val ∉ Y := fun h' => (not_lt_of_ge hp.le) ((equiv i).mp h')
      have e := marginal h i Y hy (ok i i.property)
      have l := hl (insert i.val Y) (fun e => hy (e ▸ mem_insert_self i.val Y))
      exact mul_pos hp (by unfold D; rw [← e, map_sub]; linarith)
  have nee : insert a X ≠ insert b X := by
    intro e
    have q : a ∈ insert b X := e ▸ mem_insert_self a X
    exact ax ((mem_insert.mp q).resolve_left hab)
  have nax : insert a X ≠ X := fun e => ax (e ▸ mem_insert_self a X)
  have nbx : insert b X ≠ X := fun e => bx (e ▸ mem_insert_self b X)
  rcases hz with (rfl|rfl|rfl)
  · obtain ⟨L,l⟩ := hF X
    refine ⟨L,aux X mem (fun i hi j hj => free i hi j (sub hj)) L l,?_,by simp [az.symm],by simp [bz.symm]⟩
    rw [← ea, ← eb, map_sub, map_sub]
    exact fun _ => ⟨sub_pos.mpr (l _ nax),sub_pos.mpr (l _ nbx)⟩
  · obtain ⟨L,l⟩ := hF (insert a X)
    refine ⟨L,aux _ ?_ ?_ L l,by simp [az],?_,by simp [ab]⟩
    · intro i; simp [show i.val ≠ a from ne_of_mem_of_not_mem i.property ha,mem]
    · intro i hi j hj; rcases mem_insert.mp hj with rfl|hj
      · exact fun e => na i hi (sym _ _ e)
      · exact free i hi j (sub hj)
    · rw [← ea, ← eb, map_sub, map_sub]; intro; constructor <;> linarith [l _ nax.symm,l _ nee.symm]
  · obtain ⟨L,l⟩ := hF (insert b X)
    refine ⟨L,aux _ ?_ ?_ L l,by simp [bz],by simp [ab.symm],?_⟩
    · intro i; simp [show i.val ≠ b from ne_of_mem_of_not_mem i.property hb,mem]
    · intro i hi j hj; rcases mem_insert.mp hj with rfl|hj
      · exact fun e => nb i hi (sym _ _ e)
      · exact free i hi j (sub hj)
    · rw [← ea, ← eb, map_sub, map_sub]; intro; constructor <;> linarith [l _ nbx.symm,l _ nee]
end CubeInteractions
