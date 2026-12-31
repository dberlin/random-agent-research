module

public import DenseHCEncoding

@[expose] public section

namespace DenseHC.Factor

variable {α : ℝ} {n s : ℕ}

/-- Only the graph matrix is an input. D, the positions of the regular
subgraph and the decomposition are all existential inside the promise. -/
def Hidden (α : ℝ) (u : Bool) (n s : ℕ) : Prop :=
  PromiseCircuit (fun x : MatrixBit n → Bool => Legal u (graphOf x) ∧ HasFactor α (graphOf x))
    (fun x => Hamiltonian (graphOf x)) s

def PackedHidden (α : ℝ) (u : Bool) (n s : ℕ) : Prop :=
  PromiseCircuit (fun x : Position n u → Bool => HasFactor α (graphOf (expand x)))
    (fun x => Hamiltonian (graphOf (expand x))) s

theorem Hidden.mode (h : Hidden α false n s) (u : Bool) : Hidden α u n s := by
  obtain ⟨m,hm,f,d,hf⟩ := h
  exact ⟨m,hm,f,d,fun x hx => hf x ⟨⟨hx.1.1, by simp⟩, hx.2⟩⟩

theorem Hidden.regular {u : Bool} (h : Hidden α u n s) : OneMatrix α u n s := by
  obtain ⟨m,hm,f,d,hf⟩ := h
  exact ⟨m,hm,f,d,fun x hx => hf x ⟨hx.1, graphOf x, fun _ _ he => he, hx.2⟩⟩

theorem Hidden.packed {u : Bool} (h : Hidden α u n s) (hn : 2 ≤ n) :
    PackedHidden α u n (s + 1) := by
  obtain ⟨m,hm,f,d,hf⟩ := h
  refine ⟨m + 1, Nat.succ_le_succ hm, _, d.substitute expand id ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    obtain ⟨a, v, hv⟩ := expand_signed u hn e
    exact ⟨_, ⟨a, rfl⟩, v, hv⟩
  · intro x hx
    exact hf _ ⟨expand_legal x, hx⟩

theorem Hidden.supplied (h : Hidden α false n s) : TwoMatrix α n (s + 1) := by
  obtain ⟨m,hm,f,d,hf⟩ := h
  let selectG := fun (x : PairBit n → Bool) (p : MatrixBit n) => x (false,p)
  refine ⟨m + 1, Nat.succ_le_succ hm, _, d.substitute selectG id ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨_, ⟨(false,e), rfl⟩, id, fun _ => rfl⟩
  · intro x hx
    exact hf (selectG x) ⟨hx.1, sheet x true, hx.2⟩

theorem Hidden.encodings (h : Hidden α false n s) (hn : 2 ≤ n) (u : Bool) :
    Hidden α u n s ∧ PackedHidden α u n (s + 1) ∧
    OneMatrix α u n s ∧ OnePacked α u n (s + 1) ∧
    TwoMatrix α n (s + 1) ∧ TwoPacked α u n (s + 2) := by
  have hu := h.mode u
  exact ⟨hu, hu.packed hn, hu.regular, hu.regular.packed hn, h.supplied, h.supplied.packed u hn⟩

end DenseHC.Factor
