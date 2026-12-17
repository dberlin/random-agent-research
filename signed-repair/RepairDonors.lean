module
public import RepairRetraction
@[expose] public section
noncomputable section
namespace SignedRepair.Cube
open Finset Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Choice (z : Finset I) := ↥(z.powersetCard 2) → ↥(zᶜ.powerset)

namespace Choice
variable {z : Finset I} (c : Choice z)

def donor (a : ↥(z.powersetCard 2)) := a.val ∪ (c a).val

def pick (j : Mon I) := if h : j.val ∈ z.powersetCard 2 then donor c ⟨j.val,h⟩ else j.val

def priority (z : Finset I) (j : Mon I) := if j.val ∈ z.powersetCard 2 then 0 else 3 - j.val.card

omit [Fintype I] [DecidableEq I] in
theorem subset_front (a : ↥(z.powersetCard 2)) : a.val ⊆ z := (mem_powersetCard.mp a.property).1
omit [Fintype I] [DecidableEq I] in
theorem pair_size (a : ↥(z.powersetCard 2)) : a.val.card = 2 := (mem_powersetCard.mp a.property).2

theorem front (a : ↥(z.powersetCard 2)) : donor c a ∩ z = a.val := by
  ext i; simp only [donor,mem_inter,mem_union]
  have h1 := subset_front a
  have h2 := mem_powerset.mp (c a).property
  constructor
  · rintro ⟨h|h,hi⟩
    · exact h
    · exact (mem_compl.mp (h2 h) hi).elim
  · intro hi; exact ⟨.inl hi,h1 hi⟩

theorem tail (a : ↥(z.powersetCard 2)) : donor c a ∩ zᶜ = (c a).val := by
  ext i; simp only [donor,mem_inter,mem_union,mem_compl]
  constructor
  · rintro ⟨h|h,hi⟩
    · exact (hi (subset_front a h)).elim
    · exact h
  · intro hi; exact ⟨.inr hi,mem_compl.mp ((mem_powerset.mp (c a).property) hi)⟩

theorem contains (j : Mon I) : j.val ⊆ pick c j := by
  unfold pick; split
  · exact subset_union_left
  · exact Subset.rfl

theorem only (a : ↥(z.powersetCard 2)) (j : Mon I) (h : a.val ⊆ pick c j) : a.val = j.val := by
  unfold pick at h
  split at h
  next hj =>
    have hs := subset_inter h (subset_front a)
    rw [front] at hs
    exact eq_of_subset_of_card_le hs ((mem_powersetCard.mp hj).2.trans (pair_size a).symm).le
  next => exact eq_of_subset_of_card_le h (((mem_tests _).mp j.property).trans_eq (pair_size a).symm)

theorem triangular : Triangular (pick c) (priority z) := by
  refine ⟨contains c,?_⟩
  intro i j h hn
  have hi : i.val ∉ z.powersetCard 2 := fun he => hn (Subtype.ext (only c ⟨_,he⟩ j h))
  have hc := (mem_tests _).mp i.property
  have hd := (mem_tests _).mp j.property
  by_cases hj : j.val ∈ z.powersetCard 2
  · simp [priority,hj,hi]; omega
  · simp [pick,hj] at h
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,fun e => hn (Subtype.ext e)⟩)
    simp [priority,hi,hj]; omega

def support := univ.image (pick c)

theorem nonempty : (support c).Nonempty :=
  ⟨_,mem_image.mpr ⟨⟨∅,by simp⟩,mem_univ _,rfl⟩⟩

theorem occurs (a : ↥(z.powersetCard 2)) : donor c a ∈ support c := by
  let j : Mon I := ⟨a.val,(mem_tests _).mpr (pair_size a).le⟩
  exact mem_image.mpr ⟨j,mem_univ _,by simp [pick,j,a.property]⟩

theorem unique (a : ↥(z.powersetCard 2)) (x : Finset I) (hx : x ∈ support c) (h : a.val ⊆ x) :
    x = donor c a := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  have he := only c a j h
  have hj : (⟨a.val,(mem_tests _).mpr (pair_size a).le⟩ : Mon I) = j := Subtype.ext he
  subst j; simp [pick,a.property]

theorem donor_moment (a : ↥(z.powersetCard 2)) :
    moment (uniform (support c)) a.val = uniform (support c) (donor c a) := by
  unfold moment
  rw [sum_eq_single (donor c a)]
  · exact ite_eq_left subset_union_left
  · intro x _ hx
    by_cases hs : x ∈ support c
    · exact ite_eq_right (fun h => hx (unique c a x hs h))
    · simp [uniform,hs]
  · simp

theorem signature_of_formula {L : ℕ} {R : Weights I → Weights I} (hR : Retraction (fixed z) R)
    (F : Fin L → Formula I) (hF : ∀ p ∈ fixed z, ∃ i, R p = F i p) :
    ∃ i : Fin L, ∀ a : ↥(z.powersetCard 2), ∀ x, a.val ⊆ x →
      ((F i).linear (ray z) x < 0 ↔ x = donor c a) := by
  let p := uniform (support c)
  have hp : probability p := uniform_prob (nonempty c)
  have hfix : p ∈ fixed z := ⟨hp.1,⟨p,rfl,hp.2⟩,fun x _ => hp.2 x⟩
  obtain ⟨i,t,ht,hd,he⟩ := recur hR F hF p (ray z) hfix (hR.fixes _ hfix hp.2)
    (ray_good (triangular c) z (support c) (nonempty c) rfl)
  obtain ⟨hm,hq⟩ := hR.repair _ hd
  rw [he] at hm hq
  refine ⟨i,fun a x hax => ?_⟩
  constructor
  · intro hn
    by_contra h
    have ho : x ∉ support c := fun hx => h (unique c a x hx hax)
    have hx : p x = 0 := by simp [p,uniform,ho]
    have h' := hq x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,add_zero] at h'
    exact h'.not_gt (mul_neg_of_pos_of_neg ht hn)
  · intro h; subst x
    let y := donor c a
    let q := t • (F i).linear (ray z) + p
    have hle : q y ≤ moment q a.val := by
      have ht' : ∀ u ∈ (univ : Finset (Finset I)), 0 ≤ if a.val ⊆ u then q u else 0 := by
        intro u _; split
        · exact hq u
        · exact le_rfl
      have hs := single_le_sum ht' (mem_univ y)
      rw [ite_eq_left (show a.val ⊆ y from subset_union_left)] at hs
      exact hs
    have hne : ¬ a.val ⊆ ∅ := by
      intro h; have hh := card_le_card h; rw [pair_size,card_empty] at hh; omega
    have eq : moment q a.val = p y - t := by
      rw [← same_iff.mp hm _ (pair_size a).le,moment_add,ray_moment,ite_eq_right hne,ite_eq_left (subset_front a)]
      change _ + moment (uniform (support c)) a.val = _
      rw [donor_moment]; unfold p y; ring
    rw [eq] at hle
    change t * (F i).linear (ray z) y + p y ≤ p y - t at hle
    by_contra! h
    exact (show ¬ 0 ≤ t * (F i).linear (ray z) y by linarith) (mul_nonneg ht.le h)
end Choice

/-- The same negative coordinate z is used for every donor choice. -/
theorem fixedLower (z : Finset I) {L : ℕ} (h : achievable (fixed z) L) :
    2^((Fintype.card I - z.card) * z.card.choose 2) ≤ L := by
  classical
  obtain ⟨R,hr,F,hF⟩ := h
  choose index hi using fun c : Choice z => Choice.signature_of_formula c hr F hF
  have inj : Function.Injective index := by
    intro c d he; funext a
    have hn := (hi c a (Choice.donor c a) subset_union_left).mpr rfl
    rw [he] at hn
    have he' := (hi d a (Choice.donor c a) subset_union_left).mp hn
    exact Subtype.ext (by rw [← Choice.tail c a,he',Choice.tail])
  have hb := Fintype.card_le_of_injective index inj
  simpa only [Choice,Fintype.card_fun,Fintype.card_coe,card_powerset,card_powersetCard,
    card_compl,Fintype.card_fin,← pow_mul] using hb

#print axioms fixedLower
end SignedRepair.Cube
