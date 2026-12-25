module

public import CornerThreeCut

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module Block Block.Joint Block.MultiAxis

variable {K : Type} [Field K] {n t b : ℕ}
  {G : System (univ : Finset (Fin 4)) (Fin n) K t}
  {f : Table (Fin 4) (Fin n) K} {I : Finset (Fin 4)}

namespace Three

/-- A local generator spends at least one free axis outside the low triple.
All of its key columns therefore use the same tensor with at most one free axis. -/
private theorem local_generator (card : I.card = 3) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (a : Fin n) (j : {j // Local I (G.D j)}) (b : ℕ) :
    ∃ H : Generator (Letters I n b) K, ∀ r : Row I (Fin n), ∃ u : H.Coeff,
      H.term u = fun x => locals G I a (row x) (j.val,r) := by
  let D := G.D j.val
  have loc : Local I D := j.property
  have all : I ∪ D = univ := by
    apply eq_univ_of_forall
    intro i
    exact mem_union.mpr (or_iff_not_imp_left.mpr (loc i))
  have one : (I ∩ D).card ≤ 1 := by
    have count := card_inter_add_card_union I D
    rw [all,card_univ,Fintype.card_fin] at count
    have h : D.card + 2 ≤ 4 := fixed j.val
    omega
  by_cases free : ∃ i : ↥I, i.val ∈ D
  · obtain ⟨i,hi⟩ := free
    have eq (k : ↥I) (hk : k.val ∈ D) : k = i := Subtype.ext (card_le_one_iff.mp one
      (mem_inter.mpr ⟨k.property,hk⟩) (mem_inter.mpr ⟨i.property,hi⟩))
    let fill (y : Tail (Letters I n b) i) : Row I (Fin n) := fun k =>
      if hk : k ≠ i then (y ⟨k,hk⟩).val else a
    let g (y : Tail (Letters I n b) i) := G.g j (combine I (fill y) (fun _ => a))
    refine ⟨.free i g,fun r => ⟨fun v => if key I D a (fun _ => v.val) = r then (1 : K) else 0,?_⟩⟩
    funext x
    have gen : g (dropAxis i x) = G.g j (combine I (row x) (fun _ => a)) := by
      apply fixed_on G j
      intro k hk
      by_cases low : k ∈ I
      · have ne : (⟨k,low⟩ : ↥I) ≠ i := fun h => (mem_sdiff.mp hk).2
          (show (⟨k,low⟩ : ↥I).val ∈ D by rw [h]; exact hi)
        simp [combine,stitch,low,fill,ne,dropAxis,row]
      simp [combine,stitch,low]
    have keys : key I D a (fun _ => (x i).val) = key I D a (row x) := by
      funext k
      by_cases hk : k.val ∈ D
      · rw [eq k hk]; rfl
      simp [key,hk]
    change (if key I D a (fun _ => (x i).val) = r then (1 : K) else 0) * g (dropAxis i x) =
      column I D a (G.g j) (row x) r
    simp [keys,gen,column,loc,ite_mul]
  · let g (x : Point (Letters I n b)) := G.g j (combine I (row x) (fun _ => a))
    refine ⟨.fixed g,fun r => ⟨if (fun _ : ↥I => a) = r then (1 : K) else 0,?_⟩⟩
    funext x
    have keys : key I D a (row x) = fun _ => a := by
      funext k
      simp [key,not_exists.mp free k]
    change (if (fun _ : ↥I => a) = r then (1 : K) else 0) * g x = column I D a (G.g j) (row x) r
    simp [column,loc,keys,g,ite_mul]

private theorem local_sum (card : I.card = 3) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (z : Col I (Fin n)) (a : Fin n) (b : ℕ) :
    ∃ H : Fin (Fintype.card {j // Local I (G.D j)}) → Generator (Letters I n b) K,
      ∀ w, (initialBox I z b).localSpace G a (project K z b).toLinearMap ≤ MultiAxis.space H w := by
  let e := Fintype.equivFin {j // Local I (G.D j)}
  choose H h using fun j => local_generator card fixed a j b
  refine ⟨H ∘ e.symm,fun w => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨⟨j,r⟩,rfl⟩
  change (fun x : Point (Letters I n b) => locals G I a (row x) (j,r)) ∈ MultiAxis.space (H ∘ e.symm) w
  by_cases hj : Local I (G.D j)
  · let k := e ⟨j,hj⟩
    obtain ⟨u,hu⟩ := h (e.symm k) r
    have mem := term_mem (H ∘ e.symm) w k u
    change (H (e.symm k)).term u ∈ _ at mem
    rw [hu,show e.symm k = ⟨j,hj⟩ from e.symm_apply_apply _] at mem
    exact mem
  · have zero : (fun x : Point (Letters I n b) => locals G I a (row x) (j,r)) = 0 := by
      funext x
      simp [locals,column,hj]
    rw [zero]
    exact Submodule.zero_mem _

end Three

open Three in
/-- With one high axis, every split of the three low axes costs at most the
Tucker width, and every local generator contributes at most one free axis. -/
theorem Certified.three [Infinite K] (cert : Certified G f) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (outside : ∃ a, a ∉ I) (z : Col I (Fin n)) (size : ∀ i, b ≤ (z i).val + 1)
    (nz : ∃ x, f (combine I x z) ≠ 0)
    (small : ∀ x, f (combine I x z) ≠ 0 → ∀ a : ↥I, (x a).val + 1 < b)
    (card : I.card = 3) :
    b ≤ Fintype.card (Remote G I) * max 1 (Fintype.card {j // Local I (G.D j)}) := by
  let d := Fintype.card {j // Local I (G.D j)}
  let Q := project K z b
  obtain ⟨l,hl⟩ := initial_factor f z small
  have fac : (initialBox I z b).Factors f Q.toLinearMap (l.comp Q.symm.toLinearMap) := by
    intro v
    change l (Q.symm (Q (fun x => v x.val))) = _
    rw [Q.symm_apply_apply]
    exact hl v
  obtain ⟨i,hi⟩ := outside
  let a := z ⟨i,hi⟩
  obtain ⟨H,sub⟩ := local_sum card fixed z a b
  obtain ⟨S,sp,good⟩ := Three.dense _ H sub
  let order := (Equiv.sumEmpty _ (Fin 0)).trans (Fintype.equivFin (Remote G I)).symm
  exact cert.height ⟨i,hi⟩ z size nz small Q.toLinearMap _ fac a order (fun j => Fin.elim0 j)
    (Three.test K (Letters I n b) (max 1 d)) S sp good (fun _ => cut_rank card z _ (le_max_left 1 d))

#check Certified.three
#print axioms Certified.three
end SliceCore.Corner.Locate
