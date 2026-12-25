module

public import SlackExampleBase
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackExample
open Classical Finset FullPair Joint.TwoList Rectangular

variable {J F : Type} [Field F] {t k : ℕ} {b : Bool}

theorem rest_iff {B : Type} [Fintype B] (c : Cut B) (i : B) : i ∈ c.rest ↔ i ∉ c.fixed :=
  ⟨fun h => (mem_sdiff.mp h).2, rest_mem _ _⟩

private abbrev emb : Fin 3 → Axis := ![out,fst,snd]

private theorem reduced {p : Pattern Axis} (h : p ∈ family b) :
    ∃ (c : Cut Axis) (r : Cut (Fin 3)), p = c.pat ∧ ∀ i, emb i ∈ c.fixed ↔ i ∈ r.fixed := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨_,rfl⟩
  · exact ⟨cx,single 1 0 (by decide),rfl,by decide⟩
  · exact ⟨cy,single 2 0 (by decide),rfl,by decide⟩
  · exact ⟨cxy,⟨{1,2},⟨1,by decide⟩,0,by decide⟩,rfl,by decide⟩
  · exact ⟨cxz,single 1 0 (by decide),rfl,by decide⟩
  · exact ⟨cyz,single 2 0 (by decide),rfl,by decide⟩
  · exact ⟨co,single 0 1 (by decide),rfl,by decide⟩

private def star (j : J) (x : Fin 3 → Letter t k) : Cell J t k :=
  point (j,.inl (x 0)) (x 1) (x 2) none

private theorem star_agree (j : J) {B : Finset Axis} {x y : Fin 3 → Letter t k}
    (h : ∀ i, emb i ∈ B → x i = y i) : ∀ a ∈ B, star j x a = star j y a := by
  rintro ⟨_ | _,_ | _⟩ ha
  · exact congrArg (fun u => ((j,Sum.inl u) : Index J t k)) (h 0 ha)
  · exact h 1 ha
  · exact h 2 ha
  · rfl

private theorem star_lower (M : Markers t k) (j : J) (l : ℕ)
    (h : Admits (family b) (data F M j) l) : Fintype.card (Letter t k) ≤ l := by
  obtain ⟨p,hp,f,dep,eq⟩ := h
  choose c r he hr using fun i => reduced (hp i)
  let T := fun x => data F M j (star j x)
  have rep : Rectangular.Realizes (X := fun _ : Fin 3 => Letter t k) T (fun i => (r i).pat) := by
    refine ⟨fun i B x => if B = (r i).fixed then f i (c i).fixed (star j x)
      else f i (c i).rest (star j x),?_,?_⟩
    · intro i B hb x y same
      simp only [Cut.pat,mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl
      · simp only [ite_true]
        exact dep i _ (by rw [he]; simp [Cut.pat]) _ _
          (star_agree j fun a ha => same a ((hr i a).mp ha))
      · simp only [ite_eq_right (r i).diff.symm]
        exact dep i _ (by rw [he]; simp [Cut.pat]) _ _
          (star_agree j fun a ha => same a (by rw [rest_iff,← hr,← rest_iff]; exact ha))
    · intro x
      refine (eq _).trans (sum_congr rfl fun i _ => ?_)
      rw [he]
      simp [Cut.pat,Cut.diff,Ne.symm (Cut.diff _)]
  have value (x : Fin 3 → Letter t k) : T x = d (x 1) (x 0) * d (x 2) (x 0) := by
    change (if j = j then row M (.inl (x 0)) (star j x) else (0 : F)) = _
    rw [ite_eq_left rfl,row]
    generalize x 0 = a
    have one : d (none : Tail t k) none = (1 : F) := by simp [d]
    rcases a with a | i | b <;> simp only [diag,dot,star,point,batch,fst,snd,last,one,mul_one]
  refine Joint.diagonal_partition_lower (X := fun _ : Fin 3 => Letter t k)
    (fun _ => id) ?_ ?_ (fun i => by rw [Cut.two]; decide) rep
  · intro v; simp [value,d]
  · intro x i j ne
    rw [value]
    by_cases h : x 1 = x 0
    · by_cases h' : x 2 = x 0
      · exact (ne (by fin_cases i <;> fin_cases j <;> simp [h,h'])).elim
      · simp [d,h']
    · simp [d,h]

theorem letter_card (t k : ℕ) : Fintype.card (Letter t k) = 5*t+k := by
  simp only [Letter,Plain,Fintype.card_sum,Fintype.card_fin]; omega

variable [Fintype J]

private theorem upper {T : Cell J t k → F} (a : Axis) (h : a = fst ∨ a = snd)
    (U : Finset (Grid J t k a)) (hit : ∀ x, T x ≠ 0 → x a ∈ U) : rank (allowed b) T ≤ U.card := by
  let S := U.image (Sigma.mk a : Grid J t k a → Σ i, Grid J t k i)
  apply le_trans _ (show S.card ≤ U.card from card_image_le)
  apply Rectangular.rank_le
  apply MonomialCover.admits_supported S
  · intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    have er (a : Axis) (ha : a ≠ out) : (single a out ha).rest =
        @Finset.erase Axis (fun _ _ => Classical.propDecidable _) univ a := by
      ext i; rw [rest_iff]; simp [single]
    rcases h with rfl | rfl
    · refine ⟨cx.pat,Or.inl rfl,?_⟩
      ext B; simp only [Cut.pat,cx,mem_insert,mem_singleton,er]; rfl
    · refine ⟨cy.pat,Or.inr (.inl rfl),?_⟩
      ext B; simp only [Cut.pat,cy,mem_insert,mem_singleton,er]; rfl
  exact fun x hx => ⟨a,mem_image_of_mem _ (hit x hx)⟩

theorem data_rank (F : Type) [Field F] (M : Markers t k) (j : J) (b : Bool) :
    rank (allowed b) (data F M j) = 5*t+k := by
  rw [← letter_card]
  exact le_antisymm ((upper fst (.inl rfl) univ (fun _ _ => mem_univ _)).trans card_univ.le)
    (star_lower M j _ (ranked _ _))

theorem retain_xy (F : Type) [Field F] (M : Markers t k) (j : J) {q : ℕ}
    (hq : 5*t+k < q) (S : ∀ i, Finset (Grid J t k i))
    (keep : min q (rank (allowed false) (Rect.keep S (data F M j))) =
      min q (rank (allowed false) (data F M j))) :
    ∀ a, a = fst ∨ a = snd → ∀ v, v ∈ S a := by
  intro a h v
  have size : Fintype.card (Grid J t k a) = 5*t+k := by
    rcases h with rfl | rfl <;> exact letter_card t k
  have bound := upper (b := false) (T := Rect.keep S (data F M j)) a h (S a) (by
    intro x hx
    by_contra ne
    exact hx (ite_eq_right fun hs => ne (hs a)))
  rw [data_rank, min_eq_right hq.le] at keep
  have all : S a = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,size]; exact keep.ge.trans ((min_le_right _ _).trans bound))
  rw [all]; exact mem_univ _

#check data_rank
#print axioms data_rank
#check retain_xy
#print axioms retain_xy
end SliceCore.Block.SlackExample
