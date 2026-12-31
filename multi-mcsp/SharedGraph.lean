module

public import SharedNumbering

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.ParityEdges Multi.TwistedLadder
open Multi.AdjacentReversal (colour Proper edgeOr)
open Finset Classical

variable {P : Params} (e : Vertex P ≃ Named P.n) (x : Cube P.b)

def concrete : Finset (Finset (Named P.n)) :=
  univ.biUnion fun u : Vertex P =>
    (univ.filter fun v => twistedLadder P x u v).image fun v => {e u,e v}

theorem concrete_mem {B : Finset (Named P.n)} :
    B ∈ concrete e x ↔ ∃ u v, twistedLadder P x u v ∧ {e u,e v} = B := by
  simp [concrete]

private theorem pair_mem {u v : Vertex P} (h : twistedLadder P x u v) :
    ({e u,e v} : Finset _) ∈ concrete e x := (concrete_mem e x).mpr ⟨u,v,h,rfl⟩

theorem concrete_basic (colors : ∀ u, colour (e u) = color P u) :
    Graph (concrete e x) ∧ Prism.Connected (concrete e x) ∧ Proper (concrete e x) := by
  refine ⟨?_,?_,?_⟩
  · intro B mem
    obtain ⟨u,v,h,rfl⟩ := (concrete_mem e x).mp mem
    have ne : e u ≠ e v := by
      intro eq
      have same := e.injective eq
      subst v
      exact (twistedLadder_simple_cubic P x).1 u h
    simp [ne]
  · intro a b
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    have path := twistedLadder_connected P x u v
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      refine ih.tail ((concrete_mem e x).mpr ⟨_,_,step,?_⟩)
      ext z
      simp only [mem_insert,mem_singleton]
  · intro B mem a ha b hb ne
    obtain ⟨u,v,h,rfl⟩ := (concrete_mem e x).mp mem
    have diff : colour (e u) ≠ colour (e v) := by
      rw [colors,colors]; exact (twistedLadder_proper_coloring P x).1 u v h
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (ne rfl).elim
    · exact diff
    · exact diff.symm
    · exact (ne rfl).elim

theorem concrete_degree (w : Named P.n) : #{B ∈ concrete e x | w ∈ B} = 3 := by
  obtain ⟨u,rfl⟩ := e.surjective w
  let near := univ.filter fun v => twistedLadder P x u v
  let incident := fun v => ({e u,e v} : Finset _)
  obtain ⟨irr,symm,deg⟩ := twistedLadder_simple_cubic P x
  have eq : ((concrete e x).filter fun B => e u ∈ B) = near.image incident := by
    ext B
    constructor
    · intro h
      obtain ⟨mem,inB⟩ := mem_filter.mp h
      obtain ⟨i,j,hij,rfl⟩ := (concrete_mem e x).mp mem
      simp only [mem_insert,mem_singleton,e.injective.eq_iff] at inB
      rcases inB with rfl|rfl
      · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hij⟩)
      · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,symm _ _ hij⟩,pair_comm _ _⟩
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨pair_mem e x (mem_filter.mp hv).2,mem_insert_self _ _⟩
  have inj : Set.InjOn incident near := by
    intro i hi j _ eq
    have mem : e i ∈ incident j := by rw [← eq]; simp [incident]
    simp only [incident,mem_insert,mem_singleton,e.injective.eq_iff] at mem
    rcases mem with rfl|same
    · exact (irr _ (mem_filter.mp hi).2).elim
    · exact same
  rw [eq,card_image_of_injOn inj]
  exact deg u

theorem concrete_oracle {D : Type} (S : Named P.n → Finset D) :
    edgeOr S (concrete e x) = ladder P (S ∘ e) x := by
  funext g X
  apply propext
  simp only [edgeOr,ladder,edgeORLabel,edgeOR,Bool.and_eq_true,decide_eq_true_eq,Function.comp_apply]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨B,hB,sub⟩
    obtain ⟨u,v,h,rfl⟩ := (concrete_mem e x).mp hB
    exact ⟨u,v,h,fun _ hz => sub (mem_biUnion.mpr ⟨e u,by simp,hz⟩),
      fun _ hz => sub (mem_biUnion.mpr ⟨e v,by simp,hz⟩)⟩
  · rintro ⟨u,v,h,hu,hv⟩
    refine ⟨_,pair_mem e x h,?_⟩
    intro z hz
    obtain ⟨w,hw,mem⟩ := mem_biUnion.mp hz
    rcases mem_insert.mp hw with rfl|eq
    · exact hu mem
    · rw [mem_singleton.mp eq] at mem; exact hv mem

theorem concrete_cover (k : ℕ) :
    (∃ C, Cover (concrete e x) C ∧ C.card ≤ k) ↔ ∃ S, IsVertexCover P x S ∧ S.card ≤ k := by
  constructor
  · rintro ⟨C,hC,bound⟩
    refine ⟨C.image e.symm,?_,card_image_le.trans bound⟩
    intro u v h
    obtain ⟨w,hw,hCw⟩ := hC _ (pair_mem e x h)
    have mem := mem_image_of_mem e.symm hCw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact .inl (by simpa using mem)
    · exact .inr (by simpa using mem)
  · rintro ⟨S,hS,bound⟩
    refine ⟨S.image e,?_,card_image_le.trans bound⟩
    intro B hB
    obtain ⟨u,v,h,rfl⟩ := (concrete_mem e x).mp hB
    rcases hS _ _ h with hu|hv
    · exact ⟨e u,by simp,mem_image_of_mem _ hu⟩
    · exact ⟨e v,by simp,mem_image_of_mem _ hv⟩

end Multi.OracleReplay
