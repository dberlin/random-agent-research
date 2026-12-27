module

public import FormulaComposition.CountSeven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {k u s d L : ℕ} {R : Tables k (Bits u)} {h : Bits k → Bool} {δ p q v e ε : ℝ}

def Essential (h : Bits k → Bool) :=
  ∀ i, ∃ x : Bits k, h (update x i false) ≠ h (update x i true)

def Edge (h : Bits k → Bool) (i j : Fin k) :=
  ∃ a : Blocks.Group 2 k, HasParity a (fun _ => Set.univ) h ∧
    (i = a 0 ∧ j = a 1 ∨ i = a 1 ∧ j = a 0)

theorem Edge.ne {i j : Fin k} (hij : Edge h i j) : i ≠ j := by
  obtain ⟨a,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hij <;> exact a.injective.ne (by decide)

theorem Edge.symm {i j : Fin k} (hij : Edge h i j) : Edge h j i := by
  obtain ⟨a,hp,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hij
  · exact ⟨a,hp,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨a,hp,.inl ⟨rfl,rfl⟩⟩

/-- Minimum number deleted to leave a disconnected graph, with the
usual `k-1` convention if no such deletion exists. -/
def connectivity (h : Bits k → Bool) : ℕ := sInf (insert (k-1)
  {n | ∃ J : Finset (Fin k), J.card = n ∧ ∃ S : Fin k → Prop,
    (∃ i ∉ J, S i) ∧ (∃ j ∉ J, ¬S j) ∧ ∀ i ∉ J, ∀ j ∉ J, S i → ¬S j → ¬Edge h i j})

theorem cut_le {A B : Fin k → Prop} (ha : ∃ i, ¬A i) (hb : ∃ i, ¬B i)
    (hedge : ∀ i j, ¬A i → ¬B j → ¬Edge h i j) :
    connectivity h ≤ (univ.filter fun i => A i ∧ B i).card := by
  let J := univ.filter fun i => A i ∧ B i
  have hj (i) : i ∉ J ↔ ¬(A i ∧ B i) := by simp [J]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  by_cases hn : ∃ j ∉ J, A j
  · apply Nat.sInf_le
    exact Set.mem_insert_of_mem _ ⟨J,rfl,fun i => ¬A i,⟨a,(hj a).mpr (fun hh => ha hh.1),ha⟩,
      by simpa using hn,fun i _ j hj' hi hh => hedge i j hi
        (fun h' => (hj j).mp hj' ⟨not_not.mp hh,h'⟩)⟩
  push Not at hn
  by_cases ht : ∃ i ∉ J, i ≠ b
  · apply Nat.sInf_le
    exact Set.mem_insert_of_mem _ ⟨J,rfl,fun i => i ≠ b,ht,
      ⟨b,(hj b).mpr (fun hh => hb hh.2),by simp⟩,by
        intro i hi j _ _ hj'
        obtain rfl := not_not.mp hj'
        exact hedge i _ (hn i hi) hb⟩
  have hs : univ.erase b ⊆ J := fun i hi => by
    by_contra h'
    exact ht ⟨i,h',(mem_erase.mp hi).1⟩
  refine le_trans (Nat.sInf_le (Set.mem_insert (k-1) _)) ?_
  simpa using card_le_card hs

def single (i : Fin k) : Blocks.Group 1 k := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

theorem Essential.parity (he : Essential h) (i : Fin k) :
    HasParity (single i) (fun _ => Set.univ) h := by
  obtain ⟨y,hy⟩ := he i
  refine ⟨y,fun _ => Set.mem_univ _,?_⟩
  have heq (x : Bits 1) : fill (single i) y x = update y i (x 0) := by
    funext j
    by_cases hj : j = i
    · subst j; rw [update_self]; exact fill_in (single i) y x 0
    · rw [update_of_ne hj, fill_out _ _ _ _ (fun ⟨_,h'⟩ => hj h'.symm)]
  have hx (x : Bits 1) : outer x = x 0 := by
    have hs := outer_sign x
    simp only [Fin.prod_univ_one] at hs
    cases e₁ : outer x <;> cases e₂ : x 0 <;> first | rfl | norm_num [e₁,e₂,boolSign] at hs
  cases hf : h (update y i false) with
  | false =>
    left; funext x; rw [comp_apply,heq,hx]
    cases x 0 <;> simp_all
  | true =>
    right; funext x; rw [comp_apply,heq,hx]
    cases x 0 <;> simp_all

theorem near_face {a : Blocks.Group s k} {P : Piece k u}
    (hp : HasParity a (fun _ => Set.univ) h) (hs : ∀ i, Surjective (R i))
    (ht : ∀ x, P x false = h (fun i => R i (x i))) (hd : 0 ≤ δ) :
    Near R δ (univ.image a) P := by
  obtain ⟨y,_,hy⟩ := hp
  obtain ⟨w,b,hw⟩ := face_of_parity (R := R) (e := a) (h := h) ⟨y,fun i => hs i _,hy⟩
  refine ⟨fun x => fill a w (x ∘ a), fun x => xor b (xorValue (R ∘ a) (x ∘ a)), ?_, ?_⟩
  · intro i hi x
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    obtain ⟨_,c,hc⟩ := live_xor (R ∘ a) b l (x ∘ a)
    refine ⟨fun z => ?_,c,fun z => ?_⟩
    · funext j
      by_cases hm : ∃ t, a t = j
      · obtain ⟨t,rfl⟩ := hm
        by_cases he : t = l
        · subst t; simp
        · simp [update_of_ne (a.injective.ne he)]
      · have hn : j ≠ a l := fun he => hm ⟨l,he.symm⟩
        simp only [update_of_ne hn,fill_out _ _ _ _ hm]
    · have he : update x (a l) z ∘ a = update (x ∘ a) l z := by
        funext j
        by_cases hj : j = l
        · subst j; simp
        · simp [update_of_ne hj,update_of_ne (a.injective.ne hj)]
      simp only [he]; exact hc z
  · simpa [ht,hw,prob,expUnif] using hd

theorem graph_cut (good : Good d L v e R) (sc : Scale u d δ p q)
    (hs : ∀ i, Surjective (R i)) (he : Essential h) {A B : Piece k u} {n m : ℕ}
    (hn : n ≤ L) (hm : m ≤ L) (ha : Can n A) (hb : Can m B)
    (ht : ∀ x, bind force A B x false = h (fun i => R i (x i)))
    (hA : n * v < (k : ℝ) - e) (hB : m * v < (k : ℝ) - e) :
    (k : ℝ) + connectivity h - 2*e ≤ n*v + m*v := by
  have hp (i) : Pins d R (bind force A B) i :=
    (near_face (he.parity i) hs ht sc.nonneg).pin
      (mem_image.mpr ⟨0,mem_univ _,rfl⟩) (sc.pin (sc.mono.1.trans sc.mono.2))
  let J := univ.filter fun i => ¬(Pins d R A i ∧ Pins d R B i)
  have hj (i) (hi : i ∉ J) : Pins d R A i ∧ Pins d R B i := by simpa [J] using hi
  have hh := good n hn m hm J ∅ A B (some force) ha hb (fun i hi => (hj i hi).1)
    (fun i hi => (hj i hi).2) (fun i _ => hp i)
  have hcut := cut_le (h := h) (good.missing hn ha hA) (good.missing hm hb hB) (by
    intro i j hi hj' hij
    have hne := hij.ne.symm
    obtain ⟨a,ha',he'⟩ := hij
    have hf := near_face ha' hs ht sc.nonneg
    have hm' : i ∈ univ.image a ∧ j ∈ univ.image a := by
      rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have ht' : Near R p {j} B := hf.pass hm'.1 (by
      intro l hl; obtain rfl := mem_singleton.mp hl; exact ⟨hm'.2,hne⟩) sc.first hi force (fun _ => rfl)
    exact hj' (ht'.pin (mem_singleton_self j) (sc.pin sc.mono.2)))
  have hk := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun i => Pins d R A i ∧ Pins d R B i)
  rw [card_univ,Fintype.card_fin] at hk
  have hx : (connectivity h : ℝ) + J.card ≤ k := by exact_mod_cast (Nat.add_le_add_right hcut _).trans hk.le
  simp only [card_empty,Nat.cast_zero] at hh
  linarith

end
end FormulaComposition.Selector

#print axioms FormulaComposition.Selector.graph_cut
