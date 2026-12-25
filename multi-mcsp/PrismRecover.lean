module

public import PrismModel

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical

variable {V I : Type} (m : Marks V I)

/-- The old vertices and q vertices can be identified from labels alone. -/
def IsPort : Vertex V I → Prop
  | .inl _ => True
  | .inr (_,j) => j = 1

theorem rep_ports (e : Finset V) : ∀ x ∈ rep m e, IsPort x := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  rcases port_cases m e v with h | ⟨i,_,_,h⟩
  · rw [h]; trivial
  · rw [h]; rfl

theorem block_edges (i : I) {f : Finset (Vertex V I)} (hf : f ∈ block m i) :
    f.card = 2 ∧ ¬ (∀ x ∈ f, IsPort x) := by
  simp only [block, mem_insert, mem_singleton] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp [old, new, IsPort, Fin.ext_iff]

variable [Fintype I] {E : Finset (Finset V)}

theorem graph_simple (simple : Graph E) : Graph (graph m E) := by
  intro f hf
  rcases (mem_graph m).mp hf with ⟨e,he,rfl⟩ | ⟨i,hi⟩
  · have inj : Function.Injective (port m e) := by
      intro x y eq
      simpa only [owner_port] using congrArg (owner m) eq
    rw [rep, card_image_of_injective _ inj, simple e he]
  · exact (block_edges m i hi).1

/-- The labelled mark locations, unlike the picked edges, are fixed across a family. -/
def recover (mark : I ↪ V) (F : Finset (Finset (Vertex V I))) :=
  (F.filter fun f => ∀ x ∈ f, IsPort x).image fun f =>
    f.image (Sum.elim id (fun p => mark p.1))

theorem recover_graph (E : Finset (Finset V)) : recover m.mark (graph m E) = E := by
  have eq : Sum.elim (id : V → V) (fun p : I × Fin 8 => m.mark p.1) = owner m := by
    funext x; cases x <;> rfl
  unfold recover
  rw [eq]
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hg,hp⟩ := mem_filter.mp hf
    rcases (mem_graph m).mp hg with ⟨a,ha,rfl⟩ | ⟨i,hi⟩
    · rwa [owner_rep]
    · exact ((block_edges m i hi).2 hp).elim
  · intro he
    exact mem_image.mpr ⟨rep m e,mem_filter.mpr
      ⟨(mem_graph m).mpr (.inl ⟨e,he,rfl⟩),rep_ports m e⟩,owner_rep m e⟩

theorem recover_eq {m' : Marks V I} {F : Finset (Finset V)} (same : m.mark = m'.mark)
    (eq : graph m E = graph m' F) : E = F := by
  rw [← recover_graph m E, eq, same, recover_graph]

#check graph_simple
#check recover_eq
#print axioms graph_simple
#print axioms recover_eq
end Multi.Prism
