module

public import ChartCompressWords

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost.Compress
open ChartGaussian.Inversion ChartGaussian.TestData ChartGaussian.Envelope Finset
open scoped Classical

variable {k d n : ℕ} {xs : List ℕ} {w : Word}

abbrev part (e : Slot k ≃ Fin xs.length) (w : Word) := Setoid.ker fun i => atN w.code (e i)

lemma eq_iff (e : Slot k ≃ Fin xs.length) (w : Word) (i j : Slot k) :
    part (xs := xs) e w i j ↔ atN w.code (e i) = atN w.code (e j) := Iff.rfl

lemma part_sum (e : Slot k ≃ Fin xs.length) (τ : Setoid (Slot k))
    (ht : ∀ i j, τ i j ↔ atN xs (e i) = atN xs (e j)) (F : Setoid (Slot k) → ℝ) :
    ((words xs).map fun w => F (part (xs := xs) e w)).sum =
      ∑ π : Setoid (Slot k) with π ≤ τ, F π := by
  rw [← List.sum_toFinset _ (nodup xs)]
  refine sum_bij (fun w _ => part (xs := xs) e w) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    have g := good (List.mem_toFinset.mp hw)
    refine mem_filter.mpr ⟨mem_univ _,Setoid.le_def.mpr fun {i j} hij => (ht i j).mpr ?_⟩
    rw [← g.colors _ (e i).isLt,← g.colors _ (e j).isLt,(eq_iff e w i j).mp hij]
  · intro w hw v hv he
    refine unique (List.mem_toFinset.mp hw) (List.mem_toFinset.mp hv) fun i hi j hj => ?_
    have h := (eq_iff e w (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)).symm.trans
      ((show part (xs := xs) e w _ _ ↔ part (xs := xs) e v _ _ by rw [he]).trans (eq_iff e v _ _))
    simpa using h
  · intro π hπ
    let a := fun i => Fintype.equivFin (Quotient π) (Quotient.mk π i)
    let b := fun i => if h : i < xs.length then (a (e.symm ⟨i,h⟩)).val else 0
    have hb (i) (hi : i < xs.length) (j) (hj : j < xs.length) :
        b i = b j ↔ π (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩) := by
      simp only [b,hi,hj,↓reduceDIte,a,Fin.val_inj,EmbeddingLike.apply_eq_iff_eq]
      exact Quotient.eq
    obtain ⟨w,hw,hk⟩ := complete xs b fun i hi j hj hij => by
      have h := (ht _ _).mp (Setoid.le_def.mp (mem_filter.mp hπ).2 ((hb i hi j hj).mp hij))
      simpa using h
    refine ⟨w,List.mem_toFinset.mpr hw,Setoid.ext fun i j => (hk _ (e i).isLt _ (e j).isLt).trans ?_⟩
    simpa using hb _ (e i).isLt _ (e j).isLt

noncomputable def labels (e : Slot k ≃ Fin xs.length) (hw : w ∈ words xs) :
    Quotient (part (xs := xs) e w) ≃ Fin w.owner.length := by
  let f := fun (q : Quotient (part (xs := xs) e w)) =>
    (⟨atN w.code (e q.out),(good hw).lt _ (e q.out).isLt⟩ : Fin w.owner.length)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    have h := Quotient.sound (s := part (xs := xs) e w) (a := a.out) (b := b.out) (congrArg Fin.val hab)
    simpa using h
  · intro j
    obtain ⟨i,hi,hij⟩ := (good hw).onto _ j.isLt
    refine ⟨Quotient.mk _ (e.symm ⟨i,hi⟩),Fin.ext ?_⟩
    have he := (eq_iff e w _ _).mp (Quotient.mk_out (s := part (xs := xs) e w) (e.symm ⟨i,hi⟩))
    exact he.trans (by simpa using hij)

lemma labels_mk (e : Slot k ≃ Fin xs.length) (hw : w ∈ words xs) (i : Slot k) :
    (labels e hw (Quotient.mk _ i)).val = atN w.code (e i) :=
  (eq_iff e w _ _).mp (Quotient.mk_out i)

lemma card_eq_count {α : Type} [Fintype α] (l : List ℕ) (e : α ≃ Fin l.length)
    (f : α → ℕ) (hf : ∀ i, f i = atN l (e i)) (j : ℕ) :
    (univ.filter fun i => f i = j).card = l.count j := by
  have hc (s : List ℕ) : s.count j = (s.map fun i => if i = j then 1 else 0).sum := by
    induction s with
    | nil => rfl
    | cons i s ih => by_cases h : i = j <;> simp [ih,h,Nat.add_comm]
  have hb : (univ.filter fun i => f i = j).card = ∑ i, if f i = j then (1:ℕ) else 0 := by simp
  rw [hc,hb,← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  exact Fintype.sum_equiv e _ _ fun i => by simp [hf]

lemma ofFn_pad {r : ℕ} (h : r ≤ n) (f : ℕ → ℕ) (hf : ∀ i ≥ r, f i = 0) :
    (List.ofFn fun i : Fin n => f i) =
      (List.ofFn fun i : Fin r => f i) ++ List.replicate (n-r) 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.ofFn_add,Nat.add_sub_cancel_left]
  congr 1
  rw [← List.ofFn_const]
  exact congrArg List.ofFn (funext fun i => hf _ (by simp))

/-- The library sorting functions have opaque bodies in imported modules.
Use the same insertion rule with a kernel-reducible implementation. -/
def addSize (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: t => if a ≥ b then a :: b :: t else b :: addSize a t

lemma sizes_eq (l : List ℕ) : l.foldr addSize [] = l.insertionSort (· ≥ ·) := by
  have h (a : ℕ) (s : List ℕ) : addSize a s = s.orderedInsert (· ≥ ·) a := by
    induction s <;> simp_all [addSize]
  induction l <;> simp_all

def pattern (w : Word) : Pattern :=
  (List.ofFn fun i : Fin w.owner.length => w.code.count i.val).foldr addSize []

lemma term_eq {I : Setoid (Slot k) → Enclosure} {f : Pattern → Enclosure}
    (hc : Compatible n I f) (hn : xs.length ≤ n)
    (e : Slot k ≃ Fin xs.length) (hw : w ∈ words xs) :
    I (part (xs := xs) e w) = f (pattern w) := by
  have g := good hw
  let a : Label k n := fun i => ⟨atN w.code (e i),lt_of_lt_of_le (g.lt _ (e i).isLt) (g.bound.trans hn)⟩
  have ha : part (xs := xs) e w = Setoid.ker a := by
    refine Setoid.ext fun i j => ?_
    exact (Fin.val_inj (a := a i) (b := a j))
  have he (j) : (univ.filter fun i => (a i).val = j).card = w.code.count j := by
    exact card_eq_count _ (e.trans (finCongr g.len.symm)) (fun i => (a i).val) (fun _ => rfl) j
  have hp : powers a = fun i => w.code.count i.val := by
    funext i; rw [← he]; simp [powers,Fin.val_inj]
  have hperm := List.perm_insertionSort (· ≥ ·) (List.ofFn fun i : Fin w.owner.length => w.code.count i.val)
  rw [ha,pattern,sizes_eq]
  apply hc
  · exact List.sortedGE_insertionSort
  · intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hx)
    obtain ⟨i,hi,hij⟩ := g.onto _ j.isLt
    rw [← he]
    exact card_pos.mpr ⟨e.symm ⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,by simpa [a] using hij⟩⟩
  · rw [hp,ofFn_pad (g.bound.trans hn) (fun i => w.code.count i) (by
      intro i hi; rw [← he]; simp [show ∀ j, (a j).val ≠ i from fun j =>
        (g.lt _ (e j).isLt).trans_le hi |>.ne])]
    simp only [List.length_insertionSort,List.length_ofFn]
    exact hperm.symm.append_right _

def mu (d : ℕ) (w : Word) : ℤ :=
  (List.ofFn fun i : Fin d =>
    let t := w.owner.count i.val - 1
    (-1 : ℤ)^t * t.factorial).prod

lemma mu_eq (e : Slot k ≃ Fin xs.length) (hw : w ∈ words xs) {τ : Setoid (Slot k)}
    (v : Quotient τ ≃ Fin d) (hv : ∀ i, (v (Quotient.mk τ i)).val = atN xs (e i)) :
    mobius (part (xs := xs) e w) τ = mu d w := by
  let π := part (xs := xs) e w
  have hg (i) : (v (Quotient.mk τ i)).val = atN w.owner (atN w.code (e i)) :=
    (hv i).trans ((good hw).colors _ (e i).isLt).symm
  have hle : π ≤ τ := Setoid.le_def.mpr fun {i j} hij =>
    Quotient.exact (v.injective (Fin.ext (by rw [hg,hg,(eq_iff e w _ _).mp hij])))
  rw [mobius_eq_product hle,mu,List.prod_ofFn]
  refine Fintype.prod_equiv v _ _ fun D => ?_
  have hh : blockCount π τ D = w.owner.count (v D).val := by
    have h := card_eq_count w.owner (labels e hw) (fun q => (v (Quotient.mk τ q.out)).val)
      (fun q => hg q.out) (v D).val
    simpa [blockCount,π,Fin.val_inj] using h
  change (-1 : ℤ)^(blockCount π τ D-1) * (blockCount π τ D-1).factorial = _
  rw [hh]

end SphericalCovering.ChartMiddle.Cost.Compress
