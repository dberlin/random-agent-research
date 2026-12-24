module

public import GroupEdges
public import SettingPacket

@[expose] public section
namespace GeodesicConsensus.Settings.Buffer
open Finset
open scoped Classical
noncomputable section

variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
  {a H j : ℕ}

/-- First choose a level uniformly, then a uniform setting on that level. -/
def base (l H : ℕ) (t : Fin H × Word B) : ℝ :=
  if t.2 ∈ layer B (l+t.1.val) then (1 / ((Fintype.card B).choose (l+t.1.val) : ℝ)) / H else 0

omit [DecidableEq B] in
lemma nonneg (l H : ℕ) (t : Fin H × Word B) : 0 ≤ base l H t := by
  unfold base; split <;> positivity

theorem unit (size : Fintype.card B = 2*a) (width : 2 ≤ H) (room : 2*H ≤ a) (j : ℕ) :
    ∑ t : Fin H × Word B, base (a-j-1) H t = 1 := by
  rw [Fintype.sum_prod_type]
  have level (h : Fin H) : (∑ x : Word B, base (a-j-1) H (h,x)) = 1 / (H : ℝ) := by
    have fit : a-j-1+h.val ≤ Fintype.card B := by omega
    have nz : ((Fintype.card B).choose (a-j-1+h.val) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos fit).ne'
    simp only [base,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Split.layer_count]
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,div_self nz]
  simp_rw [level]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self]
  exact_mod_cast (show H ≠ 0 by omega)

/-- The distinguished site is unset; all other coordinates read the buffer. -/
def lower (e : Option B ≃ I) (x : Word B) : Word I := fun i => (e.symm i).elim false x

omit [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I] in
@[simp] lemma lower_none (e : Option B ≃ I) (x : Word B) : lower e x (e none) = false := by
  simp [lower]

omit [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I] in
@[simp] lemma lower_some (e : Option B ≃ I) (x : Word B) (b : B) : lower e x (e (some b)) = x b := by
  simp [lower]

omit [DecidableEq B] [DecidableEq I] in
lemma lower_ones (e : Option B ≃ I) (x : Word B) : ones (lower e x) = ones x := by
  unfold ones
  rw [← Equiv.sum_comp e (fun i => (lower e x i).toNat),Fintype.sum_option]
  simp

omit [DecidableEq B] [DecidableEq I] in
private lemma slice (e : Option B ≃ I) (k : ℕ) (g : Word I → ℝ) :
    (∑ x ∈ layer B k, g (lower e x)) =
      ∑ y ∈ (layer I k).filter (fun y => y (e none) = false), g y := by
  refine sum_bij (fun x _ => lower e x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; simp [lower_ones,mem_layer.mp hx]
  · intro x _ z _ eq
    funext b; simpa using congrFun eq (e (some b))
  · intro y hy
    obtain ⟨hy,h0⟩ := mem_filter.mp hy
    let x : Word B := fun b => y (e (some b))
    have eq : lower e x = y := by
      funext i; obtain ⟨u,rfl⟩ := e.surjective i
      cases u <;> simp [x,h0]
    exact ⟨x,mem_layer.mpr (by rw [← lower_ones e x,eq]; exact mem_layer.mp hy),eq⟩

def changesAt (f : Word I → Bool) (e : Option B ≃ I) (H : ℕ) : Finset (Fin H × Word B) :=
  univ.filter fun t => f (lower e t.2) ≠ f (flip (lower e t.2) (e none))

/-- A uniform legal buffer setting gives exactly the edge experiment on the
union of that buffer with the launch site, independently of its labelling. -/
theorem probability (f : Word I → Bool) (e : Option B ≃ I) (l H : ℕ) :
    chance (base l H) (changesAt f e H) = changeChance f l H (e none) := by
  have size : Fintype.card I - 1 = Fintype.card B := by
    rw [← Fintype.card_congr e,Fintype.card_option]; omega
  rw [chance,changesAt,sum_filter,Fintype.sum_prod_type,changeChance,Finset.sum_range,sum_div]
  refine sum_congr rfl fun h _ => ?_
  let g := fun x => (jump (f x) (f (flip x (e none))) : ℝ)
  change _ = ((∑ y ∈ (layer I (l+h.val)).filter (fun y => y (e none) = false), g y) /
    ((Fintype.card I - 1).choose (l+h.val) : ℝ)) / H
  rw [← slice e _ g,size,layer,sum_filter,sum_div,sum_div]
  refine sum_congr (by ext; simp) fun x _ => ?_
  by_cases same : f (lower e x) = f (flip (lower e x) (e none)) <;>
    by_cases level : ones x = l+h.val <;> simp [base,g,jump,same,level]

/-- Within a fixed union the launch site ranges over its a+1 original zeros.
There is no assumption of symmetry on the rule or independence of the tags. -/
theorem launch (f : Word I → Bool) (size : Fintype.card I = 2*a+1)
    (width : 2 ≤ H) (room : 2*H ≤ a) (offset : j+2 ≤ H)
    (start : ∀ x, ones x = a-j-1 → f x = false)
    (stop : ∀ x, ones x = a-j-1+H → f x = true)
    (Z : Finset I) (card : Z.card = a+1) (e : I → Option B ≃ I) (site : ∀ i ∈ Z, e i none = i) :
    (∑ i ∈ Z, law (base (a-j-1) H) (changesAt f (e i) H) H none) / Z.card <
      64*(H:ℝ)^2 / (a+1) := by
  let rare := fun i => 2*(H:ℝ)*changeChance f (a-j-1) H i < 1
  have eq : (∑ i ∈ Z, law (base (a-j-1) H) (changesAt f (e i) H) H none) =
      ((Z.filter rare).card : ℝ) := by
    have count : ((Z.filter rare).card : ℝ) = ∑ _i ∈ Z.filter rare, (1 : ℝ) := by simp
    rw [count,sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [null_mass,probability,site i hi]
  rw [eq,card,Nat.cast_add,Nat.cast_one]
  apply div_lt_div_of_pos_right _ (by positivity)
  have sub : Z.filter rare ⊆ univ.filter rare := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) (rare_sites f size width room offset start stop)

end
end GeodesicConsensus.Settings.Buffer
