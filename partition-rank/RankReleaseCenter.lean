module

public import RankSequential

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart GraphWitness

variable {k : ℕ} {E J X F : Type*} [Field F] [Fintype X] [Fintype J]

abbrev Free (D : Finset X) (B : Box k X) := ∀ i x, x ∈ B i → x ∉ D

structure Site (S : System k J X F) (l r : E → Axis k) (D : Finset X) (i : Fin k) where
  A : Box k X
  a : Fin k → X → F
  p : Block J X
  L : Finset X
  le : p.n ≤ Fintype.card J
  price : L.card ≤ D.card + (2*k+1) * Fintype.card J
  keep : D ⊆ L
  adm : Admissible l r A
  fresh : Free D A
  old : ∀ t x, x ∈ A t → x ∈ L
  supp : System.Supported (A ∘ some) a
  sol : S.Solves (RingHom.id F) a
  unit : (p.mat (S.M (RingHom.id F) a i)).det ≠ 0
  piv : ∀ j, p.v j ∈ A (some i)
  best : ∀ B, Admissible l r B → Free D B → ∀ z, System.Supported (B ∘ some) z →
    S.Solves (RingHom.id F) z → Rectangle (S.M (RingHom.id F) z i) Set.univ (B (some i)) p.n

theorem site (S : System k J X F) (l r : E → Axis k) (D : Finset X) (i : Fin k) :
    Nonempty (Site S l r D i) := by
  let M (v : Fin k → X → F) := S.M (RingHom.id F) v i
  let f (A : Box k X) (v : Fin k → X → F) := width (M v) (A (some i))
  let good (A : Box k X) (v : Fin k → X → F) := Admissible l r A ∧ Free D A ∧
    System.Supported (A ∘ some) v ∧ S.Solves (RingHom.id F) v
  let P (n : ℕ) := ∃ A v, good A v ∧ f A v = n
  have init : good (fun _ => ∅) 0 := ⟨fun _ => by simp,by simp,fun _ _ _ => rfl,S.zero⟩
  obtain ⟨A,v,⟨adm,fresh,hv,sol⟩,eq⟩ := Nat.findGreatest_spec
    (show f (fun _ => ∅) 0 ≤ Fintype.card J from width_bound _ _)
    (show P (f (fun _ => ∅) 0) from ⟨_,_,init,rfl⟩)
  obtain ⟨u,w,hw,det⟩ := minor (M v) (A (some i))
  let p : Block J X := ⟨f A v,u,w⟩
  have le : p.n ≤ Fintype.card J := width_bound _ _
  let B (t : Fin k) : Block J X := if t = i then p else ⟨0,Fin.elim0,Fin.elim0⟩
  have price : ∑ t, (B t).n = p.n := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [B]
    · intro j _ ne; simp [B,ne]
  have wit (z : Fin k → X → F) : S.witness B (RingHom.id F) z = (p.mat (M z)).det := by
    unfold System.witness
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · rw [show B i = p by simp [B]]
    · intro j _ ne; simp [B,ne]
  have nz : S.witness B (RingHom.id F) v ≠ 0 := by rw [wit]; exact det
  obtain ⟨a,ha,hs,unit,thin⟩ := S.sparse B _ v hv sol nz univ
  rw [wit] at unit
  choose H hH off using fun t => thin t (mem_univ _)
  let Q := univ.image p.v
  let L := D ∪ (Q ∪ univ.biUnion H)
  let C (t : Axis k) := A t ∩ (L : Set X)
  have sub (t) : C t ⊆ A t := Set.inter_subset_left
  refine ⟨⟨C,a,p,L,le,?_,subset_union_left,fun e => (adm e).mono (sub _) (sub _),
    fun t x h => fresh t x h.1,fun _ _ h => h.2,?_,hs,unit,?_,?_⟩⟩
  · have hQ : Q.card ≤ Fintype.card J := card_image_le.trans (by simp [le])
    have hH' : (univ.biUnion H).card ≤ k * (Fintype.card J + Fintype.card J) := by
      apply card_biUnion_le.trans
      simpa [price] using sum_le_sum (s := univ) fun t _ =>
        (hH t).trans (Nat.add_le_add_left (price.le.trans le) _)
    exact (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans ((Nat.add_le_add hQ hH').trans_eq (by ring))) _)
  · intro t x hx
    by_cases e : x ∈ A (some t)
    · exact off t x fun h => hx ⟨e,mem_union_right _ (mem_union_right _
        (mem_biUnion.mpr ⟨t,mem_univ _,h⟩))⟩
    · exact ha t x e
  · exact fun j => ⟨hw j,mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))⟩
  · intro Y hy fy z hz sz
    have h : f Y z ≤ f A v := by
      rw [eq]
      exact Nat.le_findGreatest (width_bound _ _) (show P (f Y z) from ⟨_,_,⟨hy,fy,hz,sz⟩,rfl⟩)
    obtain ⟨V,hV,e⟩ := width_spec (M z) (Y (some i))
    exact ⟨V,hV.mono h,e⟩

end PartitionRank.Release
end
