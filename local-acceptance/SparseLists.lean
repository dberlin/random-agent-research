import LocalRestriction
import FirstHit

namespace LocalAcceptance.Sparse
open Finset
open scoped Classical symmDiff
noncomputable section
variable {m r w : ℕ} {G : Program m}

/-- Identify Boolean words with the support representation used by the kernel. -/
def word (m : ℕ) : Cube m ≃ GrowingBudget.Input m where
  toFun x i := decide (i ∈ x)
  invFun y := univ.filter (fun i => y i = true)
  left_inv x := by ext; simp
  right_inv y := by funext i; simp

@[simp] theorem decode {x : GrowingBudget.Input m} {i : Fin m} :
    i ∈ (word m).symm x ↔ x i = true := by simp [word]

/-- Free edges do not contribute to the support, and each test can
increase the support by at most one, including repeated tests. -/
theorem path_support {x B : Cube m} {i j : Fin G.size} {n : ℕ} (h : Path G x B i j n) :
    ∃ S : Cube m, S.card ≤ n ∧ Path G x (univ \ S) i j n := by
  induction h with
  | nil i => exact ⟨∅,by simp,.nil _⟩
  | free e _ ih =>
    obtain ⟨S,hs,hp⟩ := ih
    exact ⟨S,hs,.free e hp⟩
  | @read i j k n a e _ _ ih =>
    obtain ⟨S,hs,hp⟩ := ih
    refine ⟨insert a S,(card_insert_le ..).trans (by omega),.read e (by simp) ?_⟩
    exact hp.transfer _ _ (sdiff_subset_sdiff Subset.rfl (subset_insert ..)) (fun _ _ => Iff.rfl)

theorem index_schedule {p : List (Segment G)} (hp : p ∈ schedules G w r) :
    ∃ f : Fin r → Segment G, List.ofFn f = p ∧ ∀ i, (f i).cost ≤ w ∧ (f i).red = false := by
  induction r generalizing p with
  | zero =>
    simp [schedules] at hp
    exact ⟨Fin.elim0,by simp [hp],fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨⟨s,l⟩,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hl⟩ := mem_product.mp hm
    obtain ⟨f,he,hf⟩ := ih hl
    obtain ⟨⟨⟨a,b⟩,k⟩,hk,rfl⟩ := mem_image.mp hs
    refine ⟨Fin.cons (⟨a,b,k,false⟩ : Segment G) f,?_,?_⟩
    · simp [List.ofFn_succ,he]
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hk).2),rfl⟩
      | succ j => simpa using hf j

def repaint (f : Fin r → Segment G) (c : Fin r → Bool) :=
  List.ofFn fun i => { f i with red := c i }

theorem repaint_mem (f : Fin r → Segment G) (c : Fin r → Bool) :
    repaint f c ∈ colorings G (List.ofFn f) := by
  induction r with
  | zero => simp [repaint,colorings]
  | succ r ih =>
    rw [List.ofFn_succ,colorings]
    exact mem_image.mpr ⟨(c 0,repaint (fun j => f j.succ) (fun j => c j.succ)),
      mem_product.mpr ⟨mem_univ _,ih _ _⟩,by simp only [repaint,List.ofFn_succ]⟩

theorem valid_repaint {f : Fin r → Segment G} (hv : valid G (List.ofFn f)) (c : Fin r → Bool) :
    valid G (repaint f c) := by
  have linked' (i) (h : linked G i (List.ofFn f)) : linked G i (repaint f c) := by
    clear hv
    induction r generalizing i with
    | zero => simpa [repaint] using h
    | succ r ih =>
      rw [List.ofFn_succ, linked] at h
      rw [repaint,List.ofFn_succ,linked]
      exact ⟨h.1, ih (f := fun j => f j.succ) (c := fun j => c j.succ) _ h.2⟩
  exact ⟨linked' _ hv.1,by simpa [repaint,List.map_ofFn,Function.comp_def] using hv.2⟩

/-- A simultaneous first-hit realization for all indices, with the exact
endpoints and cost of each segment. The marked witnesses are chosen once. -/
def realizes (f : Fin r → Segment G) (L : GrowingBudget.Lists m r w) :=
  ∀ x ∈ L.domain, ∀ i : Fin r, ∀ A : Cube m, Disjoint (L.touched x i) A →
    Path G ((word m).symm x) A (f i).start (f i).stop (f i).cost

theorem actual_lists {Y : Finset (Cube m)} {f : Fin r → Segment G}
    (hf : ∀ i, (f i).cost ≤ w ∧ (f i).red = false)
    (hy : ∀ y ∈ Y, part G (List.ofFn f) false y ∅) :
    ∃ L : GrowingBudget.Lists m r w, L.domain = Y.image (word m) ∧ realizes f L := by
  let X := Y.image (word m)
  have ex (x : GrowingBudget.Input m) (i : Fin r) : ∃ S : Cube m, x ∈ X →
      S.card ≤ w ∧ Path G ((word m).symm x) (univ \ S) (f i).start (f i).stop (f i).cost := by
    by_cases h : x ∈ X
    · obtain ⟨y,hY,rfl⟩ := mem_image.mp h
      obtain ⟨S,hs,hp⟩ := path_support (hy y hY _ (List.mem_ofFn.mpr ⟨i,rfl⟩) (hf i).2)
      exact ⟨S,fun _ => ⟨hs.trans (hf i).1,by simpa using hp⟩⟩
    · exact ⟨∅,fun hx => (h hx).elim⟩
  choose support hs using ex
  let L : GrowingBudget.Lists m r w := ⟨X,support,fun x hx i => (hs x i hx).1⟩
  refine ⟨L,rfl,?_⟩
  intro x hx i A hd
  obtain ⟨hfirst,ha,_⟩ := L.first_spec hx i
  apply (hs _ i hfirst).2.transfer
  · intro j hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp hd h hj⟩
  · intro j hj
    have ht : j ∈ L.touched x i := by simpa [GrowingBudget.Lists.touched,L] using hj
    simp only [decode,ha j ht]

theorem realized_part {f : Fin r → Segment G} {L : GrowingBudget.Lists m r w}
    (paths : realizes f L) (R : Finset (Fin r)) (b : Bool) {x A} (hx : x ∈ L.domain)
    (h : ∀ i, decide (i ∈ R) = b → Disjoint (L.touched x i) A) :
    part G (repaint f (fun i => decide (i ∈ R))) b ((word m).symm x) A := by
  intro s hs hred
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
  exact paths _ hx i _ (h i hred)

/-- A family of genuine marked variations suffices. The first-hit labels of
the white segments need not be the same on every member of this family. -/
theorem rich_of_variations {f : Fin r → Segment G} {L : GrowingBudget.Lists m r w}
    (hv : valid G (List.ofFn f)) (paths : realizes f L) {x : GrowingBudget.Input m}
    (hx : x ∈ L.domain) {s : Scale} {F A : Cube m} (ha : A ⊆ F) (hcard : A.card = s.a)
    (R : Finset (Fin r)) (hw : ∀ i ∉ R, Disjoint (L.touched x i) A)
    (V : Finset (GrowingBudget.Input m)) (hV : s.v ≤ V.card)
    (hvary : ∀ y ∈ V, y ∈ L.domain ∧ (∀ j ∉ A, y j = x j) ∧
      (A ∪ (F ∩ R.biUnion (L.touched y))).card ≤ s.u) :
    rich s G (colorings G (List.ofFn f)) ((word m).symm x) F := by
  let c (i : Fin r) := decide (i ∈ R)
  have hwhite := realized_part paths R false hx (A := A) (fun i h => hw i (by simpa using h))
  obtain ⟨W,hW,hc⟩ := exists_subset_card_eq hV
  let delta (y : GrowingBudget.Input m) := (word m).symm x ∆ (word m).symm y
  have inj : Function.Injective delta := by
    intro u v h
    have := congrArg (fun t => (word m).symm x ∆ t) h
    exact (word m).symm.injective (by simpa [delta] using this)
  refine ⟨repaint f c,repaint_mem f c,valid_repaint hv c,A,ha,hcard,hwhite,
    W.image delta,(card_image_of_injective _ inj).trans hc,?_⟩
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  obtain ⟨hy',he,hu⟩ := hvary y (hW hy)
  refine ⟨?_,A ∪ (F ∩ R.biUnion (L.touched y)),union_subset ha inter_subset_left,
    subset_union_left,hu,?_⟩
  · intro j hj
    by_contra hj'
    simp [delta,mem_symmDiff,he j hj'] at hj
  · rw [show (word m).symm x ∆ delta y = (word m).symm y from symmDiff_symmDiff_cancel_left ..]
    apply realized_part paths R true hy'
    intro i hi
    have hi' : i ∈ R := by simpa using hi
    apply disjoint_left.mpr
    intro j hj hb
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hb
    exact hn (mem_union_right _ (mem_inter.mpr ⟨hl,mem_biUnion.mpr ⟨i,hi',hj⟩⟩))

#print axioms actual_lists
#print axioms rich_of_variations
end
end LocalAcceptance.Sparse
