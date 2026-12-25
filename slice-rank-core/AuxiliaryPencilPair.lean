module
public import AuxiliaryPencilAxes
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset
variable {I K R H N M F : Type} [Fintype I] [Fintype K] [Fintype H] [Fintype N] [Fintype M]
    [Field F] {X : I → Type} {A C : Finset I} {i j : I} {c : K → Cut I} {a : ℕ}
    (P : Frame X A C c (H × Bool) R F) (U : Axes X A i j (Fin a) (Fin (a+1)))
    (ha : 0 < a) (er : H × Fin (a-1) ↪ N × R) (ec : H × (Unit ⊕ Unit ⊕ Fin a) ↪ M × R)
local notation "Pt" => Tuple X
local notation "T" => insert i (insert j A)
local notation "S" => U.rowSide (Fin.mk 0 ha)
local notation "D" => U.colSide 0

def pairCuts (N M : Type) (c : K → Cut I) (h : C ⊆ A) : K ⊕ N ⊕ M → Cut I :=
  Sum.elim c (Sum.elim (fun _ => (S).cut h) (fun _ => (D).cut h))

def pairG : K ⊕ N ⊕ M → Pt → F := Sum.elim P.g (Sum.elim
    (pack (G := U.layer) (p := Prod.fst) P er (row (a := a) F))
    (pack (G := U.layer) (p := Prod.snd) P ec (col F a)))

def pairForm (h : H) := (traceAt F a h).comp (project P U.layer)

private theorem eval_split (u : K ⊕ N ⊕ M → Pt → F) : eval (pairG P U er ec) u =
    eval P.g (fun k => u (.inl k)) +
      ((∑ n : N, fun x => pairG P U er ec (.inr (.inl n)) x * u (.inr (.inl n)) x) +
       (∑ m : M, fun x => pairG P U er ec (.inr (.inr m)) x * u (.inr (.inr m)) x)) := by
  funext x
  simp only [eval,Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply]
  rfl

theorem pair_kill (h : H) (u : K ⊕ N ⊕ M → Pt → F) (du : Free (pairCuts U ha N M c P.sub) u) :
    pairForm P U h (eval (pairG P U er ec) u) = 0 := by
  rw [eval_split,map_add,map_add,map_sum,map_sum]
  have old : pairForm P U h (eval P.g (fun k => u (.inl k))) = 0 := by
    rw [pairForm,LinearMap.comp_apply,old_kill P _ _ (fun k => du (.inl k)),map_zero]
  rw [old,zero_add]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : F))
  · exact sum_eq_zero fun n _ => pack_kill P S er (row (a := a) F) (traceAt F a h)
      (trace_row F h) n _ (du (.inr (.inl n)))
  · exact sum_eq_zero fun m _ => pack_kill P D ec (col F a) (traceAt F a h)
      (trace_col F h) m _ (du (.inr (.inr m)))

theorem pair_cover (f : Pt → F) (df : Dep T f) (zero : ∀ h, pairForm P U h f = 0) :
    ∃ u, Free (pairCuts U ha N M c P.sub) u ∧ f = eval (pairG P U er ec) u := by
  let W := rows T (pairCuts U ha N M c P.sub) (pairG P U er ec)
  have mem : project P U.layer f ∈ W.map (project P U.layer) := by
    apply matrix_mem ha _ _ _ _ zero
    · intro t b
      obtain ⟨u,du,de,eq⟩ := pack_mem P S er (row (a := a) F) t b
      exact ⟨_,mem_rows (g := pairG P U er ec) (c := pairCuts U ha N M c P.sub)
        (.inr (.inl (er t).1)) u du de,eq⟩
    · intro t b
      obtain ⟨u,du,de,eq⟩ := pack_mem P D ec (col F a) t b
      exact ⟨_,mem_rows (g := pairG P U er ec) (c := pairCuts U ha N M c P.sub)
        (.inr (.inr (ec t).1)) u du de,eq⟩
  obtain ⟨y,hy,eq⟩ := mem
  obtain ⟨v,dv,ev⟩ := old_cover P U.layer (f-y)
    (fun x z e => congrArg₂ (· - ·) (df x z e) (hy.1 x z e)) (by rw [map_sub,eq,sub_self])
  have sub : f-y ∈ W := by
    let u : K ⊕ N ⊕ M → Pt → F := Sum.elim v (fun _ => 0)
    refine ⟨fun x z e => congrArg₂ (· - ·) (df x z e) (hy.1 x z e),u,?_,?_⟩
    · rintro (k|m)
      · exact dv k
      · exact fun _ _ _ => rfl
    · rw [ev,eval_split]; funext x; simp [u]
  have fin := W.add_mem sub hy
  rw [sub_add_cancel] at fin
  exact fin.2

def newV (h : H) (r : R × Fin a) (x : Pt) :=
  if U.right (x j) = r.2.castSucc then P.v (h,false) r.1 x else 0

omit [Fintype H] in
theorem pair_read (h k : H) (r : R × Fin a) (u : Pt → F) (du : Dep (univ \ insert j C) u) :
    pairForm P U h (fun x => newV P U k r x * u x) =
      if h = k then u (U.put (r.2,r.2.castSucc) (P.s r.1)) else 0 := by
  have value (l : H × Bool) (z : Cells a) :
      project P U.layer (fun x => newV P U k r x * u x) l z =
      if z.2 = r.2.castSucc then
        if l = (k,false) then u (U.put z (P.s r.1)) else 0 else 0 := by
    have eq (x : Pt) : newV P U k r (U.layer.put z x) =
        if z.2 = r.2.castSucc then P.v (k,false) r.1 x else 0 := by
      change newV P U k r (U.put z x) = _
      rw [newV,U.put_j,Equiv.apply_symm_apply,P.dv _ _ _ x (fun m hm => U.old z x m (P.sub hm))]
    rw [project_apply]
    by_cases hit : z.2 = r.2.castSucc
    · simp only [eq,hit,↓reduceIte]
      rw [P.read l (k,false) r.1 _ (Side.free_read (U.colSide 0) P.sub u du z)]
      split_ifs <;> rfl
    · simp only [eq,hit,↓reduceIte,zero_mul]; exact map_zero _
  rw [pairForm,LinearMap.comp_apply,trace_apply]
  simp [value]

/-- Pairing halves the family, multiplies the contraction count by `a`, and
adds exactly `card N + card M` cuts for arbitrary injective batch placements. -/
def pair : Frame X T (insert j C) (pairCuts U ha N M c P.sub) H (R × Fin a) F where
  sub := (D).early P.sub
  early := by
    rintro (k|n|m)
    · exact (P.early k).trans U.layer.sub
    · exact (S).early P.sub
    · exact (D).early P.sub
  g := pairG P U er ec
  fixed := by
    rintro (k|n|m)
    · exact P.fixed k
    · exact pack_fixed P S er (row (a := a) F) n
    · exact pack_fixed P D ec (col F a) m
  φ := pairForm P U
  kill := pair_kill P U ha er ec
  cover := pair_cover P U ha er ec
  s := fun r => U.put (r.2,r.2.castSucc) (P.s r.1)
  w := fun r x => if U.left (x i) = r.2 then P.w r.1 x else 0
  v := newV P U
  dw := by
    intro r x y h
    have hi : i ∈ T \ insert j C := mem_sdiff.mpr ⟨mem_insert_self _ _,fun e =>
      (mem_insert.mp e).elim U.ne.symm (fun m => U.fresh (P.sub m))⟩
    have sub : A \ C ⊆ T \ insert j C := by
      intro m hm
      exact mem_sdiff.mpr ⟨U.layer.sub (mem_sdiff.mp hm).1,fun e => (mem_insert.mp e).elim
        (fun eq => U.other (eq ▸ (mem_sdiff.mp hm).1)) (mem_sdiff.mp hm).2⟩
    simp only [h i hi,P.dw r.1 x y (fun m hm => h m (sub hm))]
  dv := by
    intro l r x y h
    simp only [newV,h j (mem_insert_self _ _),P.dv _ _ x y (fun m hm => h m (mem_insert_of_mem hm))]
  dual := by
    intro r t
    have eq := P.dw r.1 _ (P.s t.1) (fun m hm => U.old (t.2,t.2.castSucc) _ m (mem_sdiff.mp hm).1)
    simp [U.put_i,eq,P.dual,Prod.ext_iff,eq_comm,ite_and]
    split_ifs <;> rfl
  read := pair_read P U

#check pair
#print axioms pair
end SliceCore.Block.Joint.TwoList.AuxPencil
