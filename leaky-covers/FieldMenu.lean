module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace LeakyCovers.FieldMenu
open Finset Polynomial
open scoped Classical
variable {I : Type*} [Field I] {q h H : ℕ}

/-- One trial for each coefficient list, including lower degrees. -/
abbrev Coeff (I : Type*) (h : ℕ) := Fin (h+1) → I

def value (c : Coeff I h) (x : I) := ∑ r, c r * x^r.val

variable (nodes : Fin q ↪ I)

def output (c : Coeff I h) (i : Fin q) : I := value c (nodes i)

def project (S : Finset (Fin q)) (c : Coeff I h) (i : S) := output nodes c i.val

lemma value_add (c d : Coeff I h) (x : I) :
    value (c+d) x = value c x + value d x := by
  simp [value, add_mul, sum_add_distrib]

lemma value_sub (c d : Coeff I h) (x : I) :
    value (c-d) x = value c x - value d x := by
  simp [value, sub_mul, sum_sub_distrib]

/-- A simultaneous prescribed value at every selected node. This includes
empty projections and uses no lower bound on the number of nodes. -/
theorem interpolate (S : Finset (Fin q)) (hs : S.card ≤ h+1) (z : S → I) :
    ∃ c : Coeff I h, project nodes S c = z := by
  let x := fun i : S => nodes i.val
  have inj : Function.Injective x := fun _ _ e => Subtype.ext (nodes.injective e)
  let p := Lagrange.interpolate univ x z
  have deg : p ∈ degreeLT I (h+1) := by
    apply degreeLT_mono (show (univ : Finset S).card ≤ h+1 by simpa using hs)
    exact mem_degreeLT.mpr (Lagrange.degree_interpolate_lt z inj.injOn)
  refine ⟨degreeLTEquiv I _ ⟨p,deg⟩, funext fun i => ?_⟩
  exact (eval_eq_sum_degreeLTEquiv deg (x i)).symm.trans
    (Lagrange.eval_interpolate_at_node z inj.injOn (mem_univ i))

variable [Fintype I] [DecidableEq I]

theorem trials (I : Type*) [Fintype I] (h : ℕ) :
    Fintype.card (Coeff I h) = (Fintype.card I)^(h+1) := by simp [Coeff]

/-- The shift by any preimage of `z` identifies its fibre with the zero
fibre. The argument does not deduplicate polynomials with identical images. -/
theorem equal_fibers (S : Finset (Fin q)) (hs : S.card ≤ h+1) (z : S → I) :
    (univ.filter fun c : Coeff I h => project nodes S c = z).card =
      (univ.filter fun c : Coeff I h => project nodes S c = 0).card := by
  obtain ⟨d,hd⟩ := interpolate nodes S hs z
  refine card_bij' (fun c _ => c-d) (fun c _ => c+d) ?_ ?_
    (fun c _ => sub_add_cancel c d) (fun c _ => add_sub_cancel_right c d)
  · intro c hc
    have eq : project nodes S (c-d) = project nodes S c - project nodes S d :=
      funext fun _ => value_sub ..
    exact mem_filter.mpr ⟨mem_univ _, by rw [eq,(mem_filter.mp hc).2,hd,sub_self]⟩
  · intro c hc
    have eq : project nodes S (c+d) = project nodes S c + project nodes S d :=
      funext fun _ => value_add ..
    exact mem_filter.mpr ⟨mem_univ _, by rw [eq,(mem_filter.mp hc).2,hd,zero_add]⟩

/-- Exact uniform law for the restriction to at most `h+1` positions.
Counts are cross-multiplied to include the empty event. -/
theorem uniform_fiber (S : Finset (Fin q)) (hs : S.card ≤ h+1) (E : Finset (S → I)) :
    (univ.filter fun c : Coeff I h => project nodes S c ∈ E).card *
      (Fintype.card I)^S.card = (Fintype.card I)^(h+1) * E.card := by
  let b := (univ.filter fun c : Coeff I h => project nodes S c = 0).card
  have count (F : Finset (S → I)) :
      (univ.filter fun c : Coeff I h => project nodes S c ∈ F).card = F.card * b := by
    rw [← sum_card_fiberwise_eq_card_filter]
    simp_rw [equal_fibers nodes S hs]
    rw [sum_const,smul_eq_mul]
  have whole := count univ
  simp [b] at whole
  rw [count, whole]
  unfold b
  ring

private lemma union_count {X Y : Type*} [Fintype X] (s : Finset Y) (P : X → Prop)
    [DecidablePred P] (E : Y → Finset X) {a d : ℕ}
    (cover : ∀ x, P x → ∃ y ∈ s, x ∈ E y)
    (bill : ∀ y ∈ s, (E y).card * d ≤ a) :
    (univ.filter P).card * d ≤ s.card * a := by
  have sub : univ.filter P ⊆ s.biUnion E :=
    fun x hx => mem_biUnion.mpr (cover x (mem_filter.mp hx).2)
  apply (Nat.mul_le_mul_right d ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  simpa using sum_le_sum bill

private def constantEvent (I : Type*) [Fintype I] [DecidableEq I] (S : Finset (Fin q)) :
    Finset (S → I) := univ.image fun z : I => fun _ : S => z

/-- Only pair events are charged. A collision at several pairs still
discards just the single coefficient list. -/
theorem collision_count (hh : 1 ≤ h) :
    (univ.filter fun c : Coeff I h => ¬ Function.Injective (output nodes c)).card *
      Fintype.card I ≤ q.choose 2 * (Fintype.card I)^(h+1) := by
  let E := fun S : Finset (Fin q) => univ.filter fun c : Coeff I h =>
    project nodes S c ∈ constantEvent I S
  have hit (c : Coeff I h) (bad : ¬ Function.Injective (output nodes c)) :
      ∃ S ∈ powersetCard 2 (univ : Finset (Fin q)), c ∈ E S := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,ne⟩ := bad
    refine ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _, card_eq_two.mpr ⟨i,j,ne,rfl⟩⟩,
      mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨output nodes c j,mem_univ _,?_⟩⟩⟩
    funext k
    change output nodes c j = output nodes c k.val
    rcases mem_insert.mp k.property with e | e
    · rw [e,eq]
    · rw [mem_singleton.mp e]
  have bill (S) (hs : S ∈ powersetCard 2 (univ : Finset (Fin q))) :
      (E S).card * Fintype.card I ≤ Fintype.card I ^ (h+1) := by
    have size := (mem_powersetCard.mp hs).2
    have eq := uniform_fiber nodes S (h := h) (by omega) (constantEvent I S)
    rw [size,sq,← mul_assoc] at eq
    apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := I))
    exact eq.le.trans (Nat.mul_le_mul_left _ (card_image_le.trans_eq card_univ))
  simpa only [card_powersetCard, card_univ, Fintype.card_fin] using
    union_count _ _ E hit bill

/-- The sample space is a subtype of coefficient lists, not a subtype
of sets. Equal cuts from different polynomials keep their multiplicities. -/
abbrev Kept (nodes : Fin q ↪ I) (h : ℕ) :=
  {c : Coeff I h // Function.Injective (output nodes c)}

def cut (c : Kept nodes h) : Finset I := univ.image (output nodes c.val)

omit [Fintype I] in
theorem size (c : Kept nodes h) : (cut nodes c).card = q := by
  rw [cut,card_image_of_injective _ c.property,card_univ,Fintype.card_fin]

theorem survival (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card I) :
    (Fintype.card I)^(h+1) ≤ 2 * Fintype.card (Kept nodes h) ∧
      Fintype.card (Kept nodes h) ≤ (Fintype.card I)^(h+1) := by
  let P := fun c : Coeff I h => Function.Injective (output nodes c)
  have eq := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ,trials] at eq
  have half : 2 * (univ.filter fun c => ¬ P c).card ≤ (Fintype.card I)^(h+1) := by
    apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := I))
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left 2 (collision_count nodes hh)).trans
    rw [← mul_assoc,mul_comm _ ((Fintype.card I)^(h+1))]
    exact Nat.mul_le_mul_left _ room
  have kept : Fintype.card (Kept nodes h) = (univ.filter P).card := Fintype.card_subtype P
  omega

theorem kept_nonempty (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card I) :
    Nonempty (Kept nodes h) := by
  have s := (survival nodes hh room).1
  have pos : 0 < (Fintype.card I)^(h+1) := by positivity
  exact Fintype.card_pos_iff.mp (by omega)

omit [Fintype I] [DecidableEq I] in
private lemma shift_value (c : Coeff I h) (i : Fin q) (a : I) :
    output nodes (c + fun r => if r = 0 then a else 0) i = output nodes c i + a := by
  unfold output
  rw [value_add]
  simp [value,ite_mul]

/-- Add a constant to the polynomial *after* filtering. Injectivity is
preserved because every output changes by the same amount. -/
def translate (a : I) (c : Kept nodes h) : Kept nodes h :=
  ⟨c.val + fun r => if r = 0 then a else 0, by
    intro i j eq
    rw [shift_value,shift_value] at eq
    exact c.property (add_right_cancel eq)⟩

omit [Fintype I] in
lemma translate_cut (a : I) (c : Kept nodes h) (i : I) :
    i + a ∈ cut nodes (translate nodes a c) ↔ i ∈ cut nodes c := by
  simp only [cut,translate,mem_image,shift_value,add_left_inj]

private lemma hits_le (i j : I) :
    (univ.filter fun c : Kept nodes h => i ∈ cut nodes c).card ≤
      (univ.filter fun c : Kept nodes h => j ∈ cut nodes c).card := by
  apply card_le_card_of_injOn (translate nodes (j-i))
  · intro c hc
    have mem := (translate_cut nodes (j-i) c i).mpr (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [add_sub_cancel] using mem⟩
  · intro c _ d _ eq
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val eq))

/-- Exact site marginals, with all polynomial multiplicities retained. -/
theorem marginal [Nonempty (Kept nodes h)] (i : I) :
    ((univ.filter fun c : Kept nodes h => i ∈ cut nodes c).card : ℝ) /
      Fintype.card (Kept nodes h) = (q:ℝ) / Fintype.card I := by
  let hits := fun j => (univ.filter fun c : Kept nodes h => j ∈ cut nodes c).card
  have const (j) : hits j = hits i := le_antisymm (hits_le nodes j i) (hits_le nodes i j)
  have eq : hits i * Fintype.card I = q * Fintype.card (Kept nodes h) := by
    calc
      _ = ∑ j, hits j := by simp [const,mul_comm]
      _ = ∑ c : Kept nodes h, ∑ j, if j ∈ cut nodes c then 1 else 0 := by
        simp only [hits,card_filter]; rw [sum_comm]
      _ = _ := by simp [size, mul_comm]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast eq

/-- Before conditioning, count every choice of `h+1` evaluation
positions. For a fixed choice the whole event costs at most `H^(h+1)`
coefficient lists by interpolation. -/
theorem head_count (A : Finset I) :
    (univ.filter fun c : Coeff I h =>
      h < ((univ.image (output nodes c)) ∩ A).card).card ≤
        q.choose (h+1) * A.card^(h+1) := by
  let Z := fun S : Finset (Fin q) =>
    univ.image (fun z : S → A => fun i => (z i).val)
  let E := fun S : Finset (Fin q) =>
    univ.filter fun c : Coeff I h => project nodes S c ∈ Z S
  have hit (c : Coeff I h) (bad : h < ((univ.image (output nodes c)) ∩ A).card) :
      ∃ S ∈ powersetCard (h+1) (univ : Finset (Fin q)), c ∈ E S := by
    rw [← filter_mem_eq_inter, filter_image] at bad
    obtain ⟨S,sub,hs⟩ := exists_subset_card_eq (bad.trans_le card_image_le)
    let z : S → A := fun i => ⟨output nodes c i.val,(mem_filter.mp (sub i.property)).2⟩
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,
      mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨z,mem_univ _,rfl⟩⟩⟩
  have bill (S) (hs : S ∈ powersetCard (h+1) (univ : Finset (Fin q))) :
      (E S).card * 1 ≤ A.card^(h+1) := by
    have eq := (mem_powersetCard.mp hs).2
    have cnt := uniform_fiber nodes S (h := h) eq.le (Z S)
    rw [eq,mul_comm ((Fintype.card I)^(h+1))] at cnt
    have same : (E S).card = (Z S).card := mul_right_cancel₀ (by positivity) cnt
    rw [mul_one,same]
    apply card_image_le.trans
    simp [eq]
  simpa only [card_powersetCard,card_univ,Fintype.card_fin,mul_one] using
    union_count _ _ E hit bill

/-- Drop injectivity in the numerator only. This proof also covers
`q < h+1`, when the binomial and the head event are both zero. -/
theorem head (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card I)
    (A : Finset I) (ha : A.card = H) :
    ((univ.filter fun c : Kept nodes h => h < (cut nodes c ∩ A).card).card : ℝ) /
      Fintype.card (Kept nodes h) ≤
        2 * (q.choose (h+1) : ℝ) * ((H:ℝ) / Fintype.card I)^(h+1) := by
  have := kept_nonempty nodes hh room
  let bad := univ.filter fun c : Kept nodes h => h < (cut nodes c ∩ A).card
  have num : bad.card ≤ q.choose (h+1) * H^(h+1) := by
    rw [← ha]
    apply le_trans _ (head_count nodes A)
    exact card_le_card_of_injOn Subtype.val
      (fun _ hc => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩)
      (fun _ _ _ _ e => Subtype.ext e)
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have le := Nat.mul_le_mul num (survival nodes hh room).1
  calc
    _ ≤ ((q.choose (h+1):ℝ) * H^(h+1)) * (2 * Fintype.card (Kept nodes h)) := by
      exact_mod_cast le
    _ = _ := by ring

omit [DecidableEq I] in
/-- The collision budget itself ensures enough distinct evaluation
points. No additional node-existence assumption is necessary. -/
theorem nodes_exist (room : 2*q.choose 2 ≤ Fintype.card I) : Nonempty (Fin q ↪ I) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  by_cases small : q ≤ 1
  · exact small.trans Fintype.card_pos
  rw [Nat.choose_two_right] at room
  rcases q with _ | q
  · omega
  simp only [Nat.add_sub_cancel] at room
  by_cases eq : q = 1
  · subst q; norm_num at room; omega
  have : (q+1)*2 ≤ (q+1)*q := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Interface with the erosion bound. The dictionary of trials and the
node order are chosen before any head set or facet is presented. -/
theorem field_menu (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card I) :
    Nonempty (Kept nodes h) ∧
    Fintype.card (Kept nodes h) ≤ (Fintype.card I)^(h+1) ∧
    (∀ c : Kept nodes h, (cut nodes c).card = q) ∧
    (∀ i : I, ((univ.filter fun c : Kept nodes h => i ∈ cut nodes c).card : ℝ) /
      Fintype.card (Kept nodes h) ≤ (q:ℝ) / Fintype.card I) ∧
    (∀ H : ℕ, ∀ A : Finset I, A.card = H →
      ((univ.filter fun c : Kept nodes h => h < (cut nodes c ∩ A).card).card : ℝ) /
        Fintype.card (Kept nodes h) ≤
          2 * (q.choose (h+1) : ℝ) * ((H:ℝ) / Fintype.card I)^(h+1)) := by
  have := kept_nonempty nodes hh room
  exact ⟨inferInstance,(survival nodes hh room).2,size nodes,
    fun i => (marginal nodes i).le,fun _ => head nodes hh room⟩

#check interpolate
#print axioms interpolate
#check uniform_fiber
#print axioms uniform_fiber
#check collision_count
#print axioms collision_count
#check survival
#print axioms survival
#check marginal
#print axioms marginal
#check head_count
#print axioms head_count
#print axioms nodes_exist
#check field_menu
#print axioms field_menu
end LeakyCovers.FieldMenu
