module

public import Selector
public import CopyFamily

@[expose] public section
noncomputable section
namespace Multi.Clone
open Finset Classical OrderReversal
variable {n : ℕ}

lemma orient {V : Type} {E : Finset (Finset V)} (he : Graph E) :
    ∃ G : Edges V E, ∀ C, Blocks G C ↔ Cover E C := by
  choose x y hne heq using fun e : ↥E => card_eq_two.mp (he e.val e.property)
  let G : Edges V E := ⟨x,y,hne,fun i j eq => Subtype.ext ((heq i).trans (eq.trans (heq j).symm))⟩
  refine ⟨G,fun C => ⟨?_,?_⟩⟩
  · intro h e mem
    let i : ↥E := ⟨e,mem⟩
    have eq : e = {x i,y i} := heq i
    rcases h i with hx|hy
    · exact ⟨x i,by rw [eq]; simp,hx⟩
    · exact ⟨y i,by rw [eq]; simp,hy⟩
  · intro hc i
    obtain ⟨v,hv,h⟩ := hc _ i.property
    rw [heq i,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h

lemma cubic_size {E : Finset (Finset (Fin n))} (he : Graph E)
    (hc : ∀ v, #{e ∈ E | v ∈ e} = 3) : 2*E.card = 3*n := by
  calc
    _ = ∑ e ∈ E, e.card := by rw [sum_congr rfl fun e h => he e h,sum_const,smul_eq_mul,mul_comm]
    _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then 1 else 0 := sum_congr rfl fun _ _ => by simp
    _ = ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ v : Fin n, #{e ∈ E | v ∈ e} := sum_congr rfl fun _ _ => (card_filter _ _).symm
    _ = _ := by rw [sum_congr rfl fun v _ => hc v,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

def number (n : ℕ) : Fin n × Fin n ≃ Fin (n^2) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,sq])

def cloneLabels (n : ℕ) := code (n^2) ∘ number n

private lemma separate_comp {V W D : Type} {S : W → Finset D} (hs : Separates S)
    (e : V ≃ W) : Separates (S ∘ e) := by
  intro v B hb hv fail
  apply hs (e v) (B.image e) (card_image_le.trans hb)
  · intro mem
    obtain ⟨x,hx,eq⟩ := mem_image.mp mem
    exact hv (e.injective eq ▸ hx)
  · intro i hi
    obtain ⟨w,hw,h⟩ := mem_biUnion.mp (fail hi)
    exact mem_biUnion.mpr ⟨e w,mem_image_of_mem _ hw,h⟩

lemma labels_separate (n : ℕ) : Separates (cloneLabels n) :=
  separate_comp (code_separates _) (number n)

lemma labels_dictionary (hn : 2 ≤ n^2) : Dictionary (cloneLabels n) (aux (n^2)) := by
  have h := (aux_spec hn).1
  refine ⟨h.small,?_,fun v => h.complete (number n v),h.split⟩
  intro a ha
  obtain ⟨v,hv⟩ := h.localize a ha
  exact ⟨(number n).symm v,by simpa only [cloneLabels,Function.comp_apply,Equiv.apply_symm_apply] using hv⟩

variable {E : Finset (Finset (Fin n))}

def requested (G : Edges (Fin n) E) := targets (cloneLabels n) (aux (n^2)) (graph G (Fin n))

lemma requested_card (G : Edges (Fin n) E) :
    (requested G).card = (aux (n^2)).card+E.card*n^2 := by
  rw [requested,count_targets (labels_separate n) (simple G (Fin n)),count,
    Fintype.card_fin,Fintype.card_coe]

lemma clone_price (hn : 2 ≤ n^2) (he : Graph E) (G : Edges (Fin n) E)
    (hG : ∀ C, Blocks G C ↔ Cover E C) (s : ℕ) :
    Fits (requested G) s ↔ (requested G).card + coverPrice E he * n ≤ s := by
  rw [requested,joint G (labels_separate n) (labels_dictionary hn),Fintype.card_fin,Fintype.card_coe,
    count_targets (labels_separate n) (simple G (Fin n)),count,Fintype.card_fin,Fintype.card_coe]
  constructor
  · rintro ⟨C,hc,le⟩
    have h := (coverPrice_spec he _).mp ⟨C,(hG _).mp hc,le_rfl⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right n h) _).trans le
  · intro h
    obtain ⟨C,hc,le⟩ := (coverPrice_spec he _).mpr (le_refl (coverPrice E he))
    exact ⟨C,(hG _).mpr hc,(Nat.add_le_add_left (Nat.mul_le_mul_right n le) _).trans h⟩

end Multi.Clone
