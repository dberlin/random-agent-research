module

public import LayerAtomScale

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge

variable {I : Type*} [DecidableEq I] [Fintype I] {A B : Finset I} {d k j r : ℕ}

theorem choose_lower (hk : 2*r ≤ k) : (k:ℝ)^r ≤ 2^r * (r.factorial:ℝ) * k.choose r := by
  have he := Nat.pow_le_choose (α := ℝ) r k
  have h : (k:ℝ) ≤ 2 * ((k+1-r:ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(k+1-r) by omega)
  have hc := (div_le_iff₀ (by positivity : (0:ℝ) < r.factorial)).mp he
  refine (pow_le_pow_left₀ (by positivity) h r).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^r)).trans_eq (by ring)

def atomCost (d j : ℕ) : ℝ := d*(1+2^(d-j)*((d-j).factorial:ℝ))

theorem atom_top (hd : 0 < d) (hk : 2*d ≤ A.card) (B : Finset I) (hab : Disjoint A B) (i : I) :
    (A.card:ℝ)^(d-d+1)*site (atom A B d 0) d i ≤ atomCost d d * tail (atom A B d 0) d (0+d)^2 := by
  have hc : (0:ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have hb := atom_scale hab hd (by omega) (Nat.zero_le _) (show d ≤ 0+d by omega)
  by_cases hi : i ∈ A
  · rw [atom_old hab hd (by omega) (Nat.zero_le _) (by omega) hi,hb,ite_eq_right hd.not_ge]
    simp only [atomCost,Nat.sub_self,pow_one,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,zero_add]
    have hp : (0:ℝ) < A.card.choose d := by exact_mod_cast Nat.choose_pos (by omega : d ≤ A.card)
    field_simp; norm_num
  rw [atom_fresh hab hd (by omega) (Nat.zero_le _) (by omega) hi]
  simp only [Nat.cast_zero,zero_div,ite_self,zero_mul,mul_zero]
  unfold atomCost; positivity

theorem atom_mixed (hj : j < d) (hk : 2*d ≤ A.card) (hab : Disjoint A B)
    (hb : B.card = A.card^(d-j+1)) (i : I) :
    (A.card:ℝ)^(d-j+1)*site (atom A B (d-j) j) j i ≤
      atomCost d j * tail (atom A B (d-j) j) j (j+(d-j))^2 := by
  have hn : 0 < A.card := by omega
  have ha : j ≤ B.card := by
    rw [hb]
    exact le_trans (by omega : j ≤ A.card) (le_self_pow₀ hn (by omega))
  have hs : 0 < d-j := by omega
  have he := atom_scale hab hs (by omega) ha (Nat.le_add_right j (d-j))
  have hp : (0:ℝ) < A.card.choose (d-j) := by exact_mod_cast Nat.choose_pos (by omega : d-j ≤ A.card)
  have hd : (j:ℝ) ≤ d := by exact_mod_cast hj.le
  have hc : (j:ℝ) ≤ atomCost d j := hd.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity)))
  by_cases hi : i ∈ A
  · rw [atom_old hab hs (by omega) ha (Nat.le_add_right ..) hi,he,ite_eq_left le_rfl,pow_succ]
    refine le_trans ?_ (le_mul_of_one_le_right (show 0 ≤ atomCost d j by unfold atomCost; positivity)
      (le_add_of_nonneg_right (by positivity)))
    rw [mul_assoc,← mul_div_assoc (A.card:ℝ),mul_div_mul_left _ _ (by positivity : (A.card:ℝ) ≠ 0)]
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have h₁ := choose_lower (by omega : 2*(d-j) ≤ A.card)
    have h₂ : ((d-j:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d j
    unfold atomCost
    linarith only [mul_le_mul h₁ h₂ (by positivity) (by positivity),
      show 0 ≤ (d:ℝ) * A.card.choose (d-j) by positivity]
  rw [atom_fresh hab hs (by omega) ha (Nat.le_add_right ..) hi,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split
  · rw [hb,Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]; exact hc
  rw [mul_zero]; exact (Nat.cast_nonneg _).trans hc

/-- Quantitative obstruction to any reduction of the first witness-degree
    exponent. The cube has `k` old and `k^(d-j+1)` fresh coordinates. -/
theorem sharp_atom (hd : 0 < d) (hj : j ≤ d) (hk : 2*d ≤ k) :
    let X := Fin k ⊕ Fin (k^(d-j+1))
    letI : NeZero k := ⟨by omega⟩
    ∃ P W : Cube X → ℝ, Poly univ d P ∧ Poly univ k W ∧ W ≠ 0 ∧
      0 < tail P j d ∧ prob P 0 W = 1 ∧
      (k:ℝ)^(d-j+1) * b P j ^ 2 ≤ atomCost d j * tail P j d ^ 2 := by
  intro X
  have : NeZero k := ⟨by omega⟩
  let A : Finset X := univ.image Sum.inl
  let B : Finset X := univ.image Sum.inr
  have ha : A.card = k := by simp [A,card_image_of_injective _ Sum.inl_injective]
  have hb : B.card = A.card^(d-j+1) := by simp [B,ha,card_image_of_injective _ Sum.inr_injective]
  have hab : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    simp [B] at hi'
  have aux (r a : ℕ) (hr : 0 < r) (hra : r ≤ A.card) (ha' : a ≤ B.card) (he : a+r=d)
      (hl : ∀ i, (A.card:ℝ)^(d-j+1)*site (atom A B r a) j i ≤
        atomCost d j * tail (atom A B r a) j (a+r)^2) :
      0 < tail (atom A B r a) j d ∧ (k:ℝ)^(d-j+1) * b (atom A B r a) j ^ 2 ≤
        atomCost d j * tail (atom A B r a) j d ^ 2 := by
    have hu := atom_scale hab hr hra ha' (by omega : j ≤ a+r)
    rw [he] at hu
    have hp : (0:ℝ) < A.card.choose r := by exact_mod_cast Nat.choose_pos hra
    constructor
    · have hnn : 0 ≤ tail (atom A B r a) j d := Real.sqrt_nonneg _
      have hpos : 0 < tail (atom A B r a) j d ^ 2 := by rw [hu]; split <;> positivity
      exact lt_of_le_of_ne hnn fun e => by rw [← e] at hpos; norm_num at hpos
    obtain ⟨i,_,hs⟩ := exists_mem_eq_sup' univ_nonempty (site (atom A B r a) j)
    rw [b,hs,Real.sq_sqrt (show 0 ≤ site (atom A B r a) j i from sum_nonneg fun _ _ => w_nn _ _)]
    simpa only [he,ha] using hl i
  rcases hj.eq_or_lt with h|h
  · subst j
    obtain ⟨hp,hl⟩ := aux d 0 hd (by omega) (Nat.zero_le _) (by omega) (atom_top hd (by omega) B hab)
    exact ⟨_,point A,(atom_poly A B d 0).mono (by omega),(point_poly A).mono ha.le,point_ne A,hp,
      atom_prob A B (by omega) 0,hl⟩
  have hb' : j ≤ B.card := by
    rw [hb]; exact le_trans (by omega : j ≤ A.card) (le_self_pow₀ (by omega) (by omega))
  obtain ⟨hp,hl⟩ := aux (d-j) j (by omega) (by omega) hb' (by omega) (atom_mixed h (by omega) hab hb)
  exact ⟨_,point A,(atom_poly A B (d-j) j).mono (by omega),(point_poly A).mono ha.le,point_ne A,hp,
    atom_prob A B (by omega) j,hl⟩

end Layer
#print axioms Layer.sharp_atom
