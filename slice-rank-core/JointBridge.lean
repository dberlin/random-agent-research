module

public import JointCharge
public import JointPrefix

@[expose] public section
namespace SliceCore.Block.Joint
open Classical

variable {F X Y Z L G : Type} [Field F] [Fintype X] [Fintype Z]
  {q M i H w : ℕ} {C : ℕ → ℕ → ℕ → Prop}

/-- A cell can use either orientation of the shorter prefix. The rank of
its projection need not be the smaller of the two shorter ranks. -/
def Projected (C : ℕ → ℕ → ℕ → Prop) (i H w r : ℕ) : Prop :=
  ∃ a b, C i a b ∧ Projection H w a b r

/-- When the last low axis is present, the span bound in `project_last`
follows from taking a product restriction of the original slice matrix. -/
theorem projected_last {U V D W : Type} [Fintype U] [Fintype V] [Fintype D] [Fintype W]
    (T : Matrix X Z F) (rows : (V × D) × U → X) (cols : W → Z)
    (length : Fintype.card D ≤ H)
    (prev : C i (Matrix.of fun u (p : (V × D) × W) => T (rows (p.1,u)) (cols p.2)).rank
      (Matrix.of fun v (p : D × (U × W)) => T (rows ((v,p.1),p.2.1)) (cols p.2.2)).rank) :
    Projected C i H T.rank
      (Matrix.of fun vd (p : U × W) => T (rows (vd,p.1)) (cols p.2)).rank := by
  refine ⟨_, _, prev, project_last (fun u v a z => T (rows ((v,a),u)) (cols z)) length ?_⟩
  exact (T.transpose.rank_submatrix_le cols rows).trans_eq (Matrix.rank_transpose T)

/-- A full joint rank is priced by one of its cells, with a factor for
how many cells there are. This also allows an all-zero slice matrix. -/
def Priced (C : ℕ → ℕ → ℕ → Prop) (i H w M u : ℕ) : Prop :=
  ∃ r, Projected C i H w r ∧ u ≤ M*r

theorem price_cells {A : Type} [Fintype Y] (s : Finset A) (hs : s.Nonempty)
    (B : A → Matrix X Y F) (count : s.card ≤ M)
    (cells : ∀ a ∈ s, ∃ r, Projected C i H w r ∧ (B a).rank ≤ r) :
    Priced C i H w M (∑ a ∈ s, B a).rank := by
  obtain ⟨a, ha, largest⟩ := Finset.exists_max_image s (fun j => (B j).rank) hs
  obtain ⟨r, cr, bound⟩ := cells a ha
  exact ⟨r, cr, sum_rank_bound s B count fun j hj => (largest j hj).trans bound⟩

/-- Only the two queried low sides and the free low sides of the generators
need to be priced. They may use different orderings and different cells. -/
private theorem common_price [Fintype G] (u : G → ℕ) (l r : ℕ)
    (left : Priced C i H w M l) (right : Priced C i H w M r)
    (cross : ∀ g, Priced C i H w M (u g)) :
    ∃ U, Priced C i H w M U ∧ l ≤ U ∧ r ≤ U ∧ ∀ g, u g ≤ U := by
  let values := insert l (insert r (Finset.univ.image u))
  obtain ⟨U, hU, largest⟩ := Finset.exists_max_image values id ⟨l, Finset.mem_insert_self ..⟩
  refine ⟨U, ?_, largest l (by simp [values]), largest r (by simp [values]),
    fun g => largest (u g) (by simp [values])⟩
  simp only [values, Finset.mem_insert, Finset.mem_image] at hU
  rcases hU with rfl | rfl | ⟨g, _, rfl⟩
  · exact left
  · exact right
  · exact cross g

variable [Fintype L] [Fintype G]

/-- The high branch of `Grid.split`. Its ranks come from the same upper
slice matrix that supplies the crossing tests. The designated bad entry is
omitted only inside `pivot_charge`, never when pricing the two low sides. -/
theorem high_split {D : Type} [Preorder D] {h x y : ℕ}
    (pos : 0 < height q M i) (T : Matrix X Z F) (A : Matrix X L F)
    (K : G → Crossing F X (Fin (h+1) → Fin (height q M i)))
    (lo : (Fin (h+1) → Fin (height q M i)) → D) (hi : Z ↪ D)
    (below : ∀ t z, lo t ≤ hi z)
    (P : D → X → Prop) (lower : ∀ a, IsLowerSet {d | P d a})
    (bad : Set (D × X)) (single : bad.Subsingleton)
    (support : ∀ z a, T a z ≠ 0 → P (hi z) a ∨ (hi z, a) ∈ bad)
    (interp : ∀ t : (Fin (h+1) → Fin (height q M i)) → X → F, ∃ d m,
      ∀ b a, P (lo b) a → generated A K d m b a = t b a)
    (annihilate : ∀ (l : L) (d : Z → F), (∑ z, ∑ a, T a z * (A a l * d z)) = 0)
    (cross : ∀ g, ∃ j : Fin (h+1), ∀ b a, (K g).setting (Function.update b j a) = (K g).setting b)
    (count : Fintype.card G ≤ q)
    (costs : ∀ g, Priced C i (height q M i) T.rank M ((K g).joint T).rank)
    {l r : ℕ} (left : Priced C i (height q M i) T.rank M l)
    (right : Priced C i (height q M i) T.rank M r)
    (last : Move (height q M (i+1)) l r x y) :
    ∃ w U, height q M i * (w-1) ≤ q * U ∧
      (∃ a b s, C i a b ∧ Projection (height q M i) w a b s ∧ U ≤ M*s) ∧
      (x ≤ U ∧ y ≤ U * height q M (i+1) ∨ y ≤ U ∧ x ≤ U * height q M (i+1)) := by
  obtain ⟨U, ⟨s, ⟨a,b,cell,proj⟩, bound⟩, hl, hr, prices⟩ :=
    common_price (fun g => ((K g).joint T).rank) l r left right costs
  have charge := pivot_charge pos T A K lo hi below P lower bad single support interp
    annihilate cross count prices
  refine ⟨T.rank, U, charge, ⟨a,b,s,cell,proj,bound⟩, ?_⟩
  rcases last with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
  · exact Or.inl ⟨hl, hy.trans (Nat.mul_le_mul_right _ hr)⟩
  · exact Or.inr ⟨hr, hx.trans (Nat.mul_le_mul_right _ hl)⟩

#check projected_last
#print axioms projected_last
#check price_cells
#print axioms price_cells
#check high_split
#print axioms high_split
end SliceCore.Block.Joint
