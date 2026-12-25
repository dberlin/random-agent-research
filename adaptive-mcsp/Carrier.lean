module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {A G : Type}

private theorem prune_carriers_aux (labels : A → Finset G) (l : ℕ) (live : Finset G)
    (s : Finset A) (covers : ∀ a ∈ s, labels a ⊆ live) :
    ∃ t ⊆ s, s.card ≤ t.card + live.card * l ∧
      ∀ a ∈ t, ∀ g ∈ labels a, l ≤ #{b ∈ t | g ∈ labels b} := by
  induction live using Finset.strongInductionOn generalizing s with
  | _ live ih =>
    by_cases h : ∀ a ∈ s, ∀ g ∈ labels a, l ≤ #{b ∈ s | g ∈ labels b}
    · exact ⟨s, Subset.rfl, Nat.le_add_right _ _, h⟩
    push Not at h
    obtain ⟨a,ha,g,hg,small⟩ := h
    have mem := covers a ha hg
    let rest := s.filter (fun b => g ∉ labels b)
    have sub : rest ⊆ s := filter_subset _ _
    have next (b) (hb : b ∈ rest) : labels b ⊆ live.erase g := by
      intro i hi
      exact mem_erase.mpr ⟨fun e => (mem_filter.mp hb).2 (e ▸ hi), covers b (sub hb) hi⟩
    obtain ⟨t,ht,cost,good⟩ := ih _ (erase_ssubset mem) rest next
    refine ⟨t,ht.trans sub,?_,good⟩
    have eq := card_filter_add_card_filter_not (s := s) (fun b => g ∈ labels b)
    rw [← card_erase_add_one mem, Nat.add_mul, Nat.one_mul]
    unfold rest at cost
    omega

/-- Charge each deletion to a label that disappears, irrespective of where or
how often that label occurred in a witness. -/
theorem prune_carriers [Fintype G] (labels : A → Finset G) (l : ℕ) (s : Finset A) :
    ∃ t ⊆ s, s.card ≤ t.card + Fintype.card G * l ∧
      ∀ a ∈ t, ∀ g ∈ labels a, l ≤ #{b ∈ t | g ∈ labels b} := by
  simpa only [card_univ] using prune_carriers_aux labels l univ s (fun _ _ => subset_univ _)

/-- `children a g` uses one fixed occurrence of incoming label `g` in donor
`a`. Only values at carried labels matter. The ordered requests may repeat. -/
structure Carrier (A G : Type) where
  labels : A → Finset G
  size : G → ℕ
  root : A → List G
  children : A → G → List G

namespace Carrier
variable {D : Carrier A G} {s t : Finset A} {m l : ℕ} {gs : List G} {w : List A}

def mass (D : Carrier A G) (gs : List G) : ℕ := (gs.map D.size).sum

/-- Every request is available in its issuing donor's original tree. -/
structure Valid (D : Carrier A G) (s : Finset A) (m : ℕ) : Prop where
  root_mem : ∀ a ∈ s, ∀ g ∈ D.root a, g ∈ D.labels a
  root_size : ∀ a ∈ s, m = 1 + D.mass (D.root a)
  child_mem : ∀ a ∈ s, ∀ g ∈ D.labels a, ∀ h ∈ D.children a g, h ∈ D.labels a
  child_size : ∀ a ∈ s, ∀ g ∈ D.labels a, D.size g = 1 + D.mass (D.children a g)

theorem Valid.mono (v : D.Valid s m) (sub : t ⊆ s) : D.Valid t m where
  root_mem a ha := v.root_mem a (sub ha)
  root_size a ha := v.root_size a (sub ha)
  child_mem a ha := v.child_mem a (sub ha)
  child_size a ha := v.child_size a (sub ha)

/-- A preorder expansion consumes the first pending request, putting all
its children before the remaining requests. The empty queue takes no donors. -/
inductive Expansion (D : Carrier A G) (t : Finset A) : List G → List A → Prop
  | nil : Expansion D t [] []
  | step {a g gs w} : a ∈ t → g ∈ D.labels a →
      Expansion D t (D.children a g ++ gs) w → Expansion D t (g :: gs) (a :: w)

inductive History (D : Carrier A G) (t : Finset A) : List A → Prop
  | root {a w} : a ∈ t → D.Expansion t (D.root a) w → History D t (a :: w)

private theorem Valid.step_mass (v : D.Valid t m) {a g} (ha : a ∈ t) (hg : g ∈ D.labels a)
    (gs : List G) : D.mass (g :: gs) = D.mass (D.children a g ++ gs) + 1 := by
  simp only [mass, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  have size := v.child_size a ha g hg
  unfold mass at size
  omega

theorem Expansion.length_eq (h : D.Expansion t gs w) (v : D.Valid t m) : w.length = D.mass gs := by
  induction h with
  | nil => rfl
  | step ha hg _ ih => rw [List.length_cons, ih, v.step_mass ha hg]

theorem History.length_eq (h : D.History t w) (v : D.Valid t m) : w.length = m := by
  cases h with
  | root ha e => rw [List.length_cons, e.length_eq v, v.root_size _ ha, Nat.add_comm]

/-- A prefix of the ordered requests has a forced donor boundary. In
particular a first subtree is exactly the first `size g` entries. -/
theorem Expansion.split {front back : List G} (h : D.Expansion t (front ++ back) w)
    (v : D.Valid t m) : D.Expansion t front (w.take (D.mass front)) ∧
      D.Expansion t back (w.drop (D.mass front)) := by
  induction w generalizing front with
  | nil =>
    cases front with
    | nil => exact ⟨.nil,h⟩
    | cons g gs => rw [List.cons_append] at h; cases h
  | cons a w ih =>
    cases front with
    | nil => exact ⟨.nil,h⟩
    | cons g gs =>
      rw [List.cons_append] at h
      cases h with
      | step ha hg e =>
        rw [← List.append_assoc] at e
        obtain ⟨left,right⟩ := ih e
        rw [v.step_mass ha hg]
        exact ⟨.step ha hg left,right⟩

/-- The continuations may depend on the first donor. Prefixing is injective
within each fibre, and distinct first donors give disjoint fibres. -/
private theorem count_heads (heads : Finset A) (k : ℕ) (P : List A → Prop)
    (next : ∀ a ∈ heads, ∃ tails : Finset (List A), k ≤ tails.card ∧ ∀ w ∈ tails, P (a :: w)) :
    ∃ words : Finset (List A), heads.card * k ≤ words.card ∧ ∀ w ∈ words, P w := by
  let tails (a : ↥heads) := (next a a.property).choose
  let fibre (a : ↥heads) := (tails a).image (List.cons a.val)
  have disj : (↑heads.attach : Set ↥heads).PairwiseDisjoint fibre := by
    intro a _ b _ ne
    refine disjoint_left.mpr fun w ha hb => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨z,_,eq⟩ := mem_image.mp hb
    exact ne (Subtype.ext (List.cons.inj eq).1.symm)
  refine ⟨heads.attach.biUnion fibre,?_,?_⟩
  · rw [card_biUnion disj]
    calc
      _ = ∑ _a ∈ heads.attach, k := by rw [sum_const, card_attach, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := sum_le_sum fun a _ => by
        unfold fibre
        rw [card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)]
        exact (next a a.property).choose_spec.1
  · intro w hw
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact (next a a.property).choose_spec.2 z hz

/-- Induct on the total pending subtree size, not the shape. Every legal
choice decreases that total by one and supplies all newly requested labels. -/
theorem forest_count (v : D.Valid t m)
    (large : ∀ a ∈ t, ∀ g ∈ D.labels a, l ≤ #{b ∈ t | g ∈ D.labels b})
    (live : ∀ g ∈ gs, ∃ a ∈ t, g ∈ D.labels a) :
    ∃ words : Finset (List A), l ^ D.mass gs ≤ words.card ∧ ∀ w ∈ words, D.Expansion t gs w := by
  generalize eq : D.mass gs = n
  induction n using Nat.strong_induction_on generalizing gs with
  | ind n ih =>
    cases gs with
    | nil =>
      subst n
      exact ⟨{[]}, by simp [mass], by simp [Expansion.nil]⟩
    | cons g gs =>
      obtain ⟨a,ha,hg⟩ := live g (List.mem_cons_self ..)
      have pos := v.step_mass ha hg gs
      have hn : n - 1 < n := by omega
      let heads := t.filter (fun b => g ∈ D.labels b)
      have many : l ≤ heads.card := large a ha g hg
      have next (b) (hb : b ∈ heads) : ∃ tails : Finset (List A), l ^ (n-1) ≤ tails.card ∧
          ∀ w ∈ tails, D.Expansion t (g :: gs) (b :: w) := by
        obtain ⟨bt,bg⟩ := mem_filter.mp hb
        have available (i) (hi : i ∈ D.children b g ++ gs) : ∃ c ∈ t, i ∈ D.labels c := by
          rcases List.mem_append.mp hi with child | later
          · exact ⟨b,bt,v.child_mem b bt g bg i child⟩
          · exact live i (List.mem_cons_of_mem _ later)
        have step := v.step_mass bt bg gs
        obtain ⟨tails,num,legal⟩ := ih (n-1) hn available (by omega)
        exact ⟨tails,num,fun w hw => .step bt bg (legal w hw)⟩
      obtain ⟨words,num,legal⟩ := count_heads heads _ _ next
      refine ⟨words,?_,legal⟩
      calc
        l ^ n = l ^ ((n-1)+1) := by congr 1; omega
        _ = l * l ^ (n-1) := pow_succ' _ _
        _ ≤ _ := (Nat.mul_le_mul_right _ many).trans num

theorem label_count (v : D.Valid t m)
    (large : ∀ a ∈ t, ∀ g ∈ D.labels a, l ≤ #{b ∈ t | g ∈ D.labels b})
    {g : G} (live : ∃ a ∈ t, g ∈ D.labels a) :
    ∃ words : Finset (List A), l ^ D.size g ≤ words.card ∧
      ∀ w ∈ words, w.length = D.size g ∧ D.Expansion t [g] w := by
  obtain ⟨words,num,legal⟩ := forest_count (gs := [g]) v large (by simpa using live)
  refine ⟨words,by simpa [mass] using num,fun w hw => ⟨?_,legal w hw⟩⟩
  simpa [mass] using (legal w hw).length_eq v

theorem history_count (v : D.Valid t m)
    (large : ∀ a ∈ t, ∀ g ∈ D.labels a, l ≤ #{b ∈ t | g ∈ D.labels b}) :
    ∃ words : Finset (List A), t.card * l ^ (m-1) ≤ words.card ∧
      ∀ w ∈ words, w.length = m ∧ D.History t w := by
  apply count_heads
  intro a ha
  obtain ⟨tails,num,legal⟩ := forest_count (gs := D.root a) v large
    (fun g hg => ⟨a,ha,v.root_mem a ha g hg⟩)
  have size : m - 1 = D.mass (D.root a) := by have := v.root_size a ha; omega
  refine ⟨tails,by rwa [size],?_⟩
  intro w hw
  have h := History.root ha (legal w hw)
  exact ⟨h.length_eq v,h⟩

/-- The complete pruning and history bound, without fixing an ordered tree. -/
theorem prune_count [Fintype G] (v : D.Valid s m) (l : ℕ) :
    ∃ t ⊆ s, s.card ≤ t.card + Fintype.card G * l ∧
      ∃ words : Finset (List A), t.card * l ^ (m-1) ≤ words.card ∧
        ∀ w ∈ words, w.length = m ∧ D.History t w := by
  obtain ⟨t,sub,cost,large⟩ := prune_carriers D.labels l s
  exact ⟨t,sub,cost,history_count (v.mono sub) large⟩

#check prune_carriers
#check Expansion.split
#check label_count
#check history_count
#check prune_count
#print axioms prune_carriers
#print axioms Expansion.split
#print axioms label_count
#print axioms history_count
#print axioms prune_count
end Carrier
end
end AdaptiveMCSP
