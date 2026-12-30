module

public import DenseHCHeadline

@[expose] public section

namespace DenseHC
open Filter

/-- Renaming input wires (without signs) does not cost even an output gate. -/
theorem Steps.rename {X Y : Type} {S : Signal Y → Prop} {T : Signal X → Prop}
    {n : Nat} {f : Signal Y} (d : Steps S n f) (p : X → Y)
    (h : ∀ g, S g → T (g ∘ p)) : Steps T n (f ∘ p) := by
  induction d generalizing T with
  | output hf => exact Steps.output (h _ hf)
  | @gate S a b out n op ha hb _ ih =>
    apply Steps.gate op (h _ ha) (h _ hb)
    apply ih
    rintro g (hg|rfl)
    · exact Or.inl (h _ hg)
    · exact Or.inr rfl

/-- One wire per ordered nonloop arc, or one per unordered pair. -/
abbrev Position (n : ℕ) (u : Bool) :=
  {p : Fin n × Fin n // if u then p.1 < p.2 else p.1 ≠ p.2}

def compress {n : ℕ} (u : Bool) (x : Fin n × Fin n → Bool) (p : Position n u) : Bool := x p.val

def readEdges {n : ℕ} {u : Bool} (x : Position n u → Bool) : DGraph (Fin n) :=
  fun i j => ∃ p, x p = true ∧ (p.val = (i,j) ∨ (u = true ∧ p.val = (j,i)))

theorem compress_legal {n : ℕ} {u : Bool} {x : Fin n × Fin n → Bool} (h : Legal u (graphOf x)) :
    readEdges (compress u x) = graphOf x := by
  funext i j
  apply propext
  constructor
  · rintro ⟨p,hp,he|⟨hu,he⟩⟩
    · unfold compress at hp
      rw [he] at hp
      exact hp
    · unfold compress at hp
      rw [he] at hp
      exact h.2 hu j i hp
  · intro he
    have ne : i ≠ j := fun eq => h.1 j (eq ▸ he)
    cases u with
    | false => exact ⟨⟨(i,j),ne⟩,he,Or.inl rfl⟩
    | true =>
      rcases lt_or_gt_of_ne ne with hl|hr
      · exact ⟨⟨(i,j),hl⟩,he,Or.inl rfl⟩
      · exact ⟨⟨(j,i),hr⟩,h.2 rfl i j he,Or.inr ⟨rfl,rfl⟩⟩

def EdgeCircuit {n : ℕ} (u : Bool) (G : DGraph (Fin n)) (s : ℕ) :=
  PromiseCircuit (fun x : Position n u → Bool => SameDegrees (readEdges x) G)
    (fun x => Hamiltonian (readEdges x)) s

theorem EdgeCircuit.matrix {n : ℕ} {u : Bool} {G : DGraph (Fin n)} {s : ℕ} (hc : EdgeCircuit u G s) :
    OnDegrees u G s := by
  obtain ⟨m,hm,f,d,hf⟩ := hc
  refine ⟨m,hm,_,d.rename (compress u) ?_,?_⟩
  · rintro g ⟨p,rfl⟩
    exact ⟨p.val,rfl⟩
  · rintro x ⟨hl,hd⟩
    have eq := compress_legal hl
    have hdeg : SameDegrees (readEdges (compress u x)) G := by rw [eq]; exact hd
    change f (compress u x) = true ↔ Hamiltonian (graphOf x)
    rw [← eq]
    exact hf (compress u x) hdeg

theorem edge_bound {σ : ℝ} (hσ : 0 < σ) (ed : EDLower σ)
    {u : Bool} {K : ℕ} (hK : 1 ≤ K) (family : SquareRootFamily u K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ G : DGraph (Fin n), Legal u G ∧
      ∀ s : ℕ, EdgeCircuit u G s → c * (n : ℝ)^2 * (Nat.log 2 n : ℝ)^σ ≤ s := by
  obtain ⟨c,hc,h⟩ := fixed_degree_bound hσ ed hK family
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨G,hg,he⟩ := hn
  exact ⟨G,hg,fun s hs => he s hs.matrix⟩

end DenseHC
