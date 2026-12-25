module
public import AuxiliaryPencilPair
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset

variable {I K R H F : Type} [Fintype I] [Fintype K] [Fintype H] [Fintype R]
    [Field F] {X : I → Type} {A C : Finset I} {i j : I} {c : K → Cut I} {a t : ℕ}
    (P : Frame X A C c (H × Bool) R F) (U : Axes X A i j (Fin a) (Fin (a+1)))
local notation "Pt" => Tuple X
local notation "T" => insert i (insert j A)

abbrev ExactPairIdx (K H : Type) (t : ℕ) := K ⊕ (H × Fin t) ⊕ (H × Fin t) ⊕ (H × Fin 3)

/-- Old cuts, full row batches, full column batches, then single column equations. -/
def exactPairCuts (H : Type) (t : ℕ) (c : K → Cut I) (h : C ⊆ A) : ExactPairIdx K H t → Cut I :=
  Sum.elim c (Sum.elim (fun _ => ⟨insert i C,insert_nonempty _ _,j,fun e =>
    (mem_insert.mp e).elim U.ne (fun m => U.other (h m))⟩) (Sum.elim
      (fun _ => (U.colSide 0).cut h) (fun _ => (U.colSide 0).cut (Subset.refl A))))

namespace ExactPair

/-- Fixing every old axis retains the same residual maps and just one contraction.
Thus `pack_mem` needs no old coordinates in its multiplier for the last three cuts. -/
def singleton (r : R) : Frame X A A c (H × Bool) Unit F where
  sub := Subset.refl A
  early := P.early
  g := P.g
  fixed := P.fixed
  φ := P.φ
  kill := P.kill
  cover := P.cover
  s := fun _ => P.s r
  w := fun _ _ => 1
  v := fun l _ => P.v l r
  dw := fun _ _ _ _ => rfl
  dv := fun l _ x y e => P.dv l r x y (fun k hk => e k (P.sub hk))
  dual := by intro r s; simp
  read := fun l m _ u du => P.read l m r u (fun x y e => du x y fun k hk =>
    e k (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hk).2 (P.sub h)⟩))

variable (r : R) (er : Fin t × R ≃ Fin (a-1)) (ec : (Fin t × R) ⊕ Fin 3 ≃ Unit ⊕ Unit ⊕ Fin a)

def rowData (F H : Type) [Field F] (n : (H × Fin t) × R) :=
  row (a := a) F (n.1.1,er (n.1.2,n.2))

def colData (F H : Type) [Field F] (n : (H × Fin t) × R) :=
  col F a (n.1.1,ec (.inl (n.1.2,n.2)))

def lastData (F H : Type) [Field F] (n : (H × Fin 3) × Unit) :=
  col F a (n.1.1,ec (.inr n.1.2))

local notation "E" => Function.Embedding.refl ((H × Fin t) × R)
local notation "L" => Function.Embedding.refl ((H × Fin 3) × Unit)
local notation "D" => U.colSide 0
local notation "cuts" => exactPairCuts U H t c P.sub

def generators : ExactPairIdx K H t → Pt → F := Sum.elim P.g (Sum.elim
    (pack (G := U.layer) (p := Prod.fst) P E (rowData er F H)) (Sum.elim
    (pack (G := U.layer) (p := Prod.snd) P E (colData ec F H))
    (pack (G := U.layer) (p := Prod.snd) (singleton P r) L (lastData ec F H))))

local notation "Gens" => generators P U r er ec

private theorem eval_split (u : ExactPairIdx K H t → Pt → F) : eval Gens u =
    eval P.g (fun k => u (.inl k)) +
      ((∑ n : H × Fin t, fun x => Gens (.inr (.inl n)) x * u (.inr (.inl n)) x) +
       ((∑ n : H × Fin t, fun x => Gens (.inr (.inr (.inl n))) x * u (.inr (.inr (.inl n))) x) +
        (∑ n : H × Fin 3, fun x => Gens (.inr (.inr (.inr n))) x * u (.inr (.inr (.inr n))) x))) := by
  funext x
  simp only [eval,Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply]
  rfl

variable (pos : 0 < a)
local notation "S" => U.rowSide (Fin.mk 0 pos)

include pos in
theorem kill (h : H) (u : ExactPairIdx K H t → Pt → F) (du : Free cuts u) :
    pairForm P U h (eval Gens u) = 0 := by
  rw [eval_split,map_add,map_add,map_add,map_sum,map_sum,map_sum]
  have old : pairForm P U h (eval P.g (fun k => u (.inl k))) = 0 := by
    rw [pairForm,LinearMap.comp_apply,old_kill P _ _ (fun k => du (.inl k)),map_zero]
  rw [old,zero_add]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : F))
  · exact sum_eq_zero fun n _ => pack_kill P S E (rowData er F H) (traceAt F a h)
      (fun _ => trace_row F h _) n _ (du (.inr (.inl n)))
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : F))
  · exact sum_eq_zero fun n _ => pack_kill P D E (colData ec F H) (traceAt F a h)
      (fun _ => trace_col F h _) n _ (du (.inr (.inr (.inl n))))
  · exact sum_eq_zero fun n _ => pack_kill (singleton P r) D L (lastData ec F H) (traceAt F a h)
      (fun _ => trace_col F h _) n _ (du (.inr (.inr (.inr n))))

include pos in
theorem cover (f : Pt → F) (df : Dep T f) (zero : ∀ h, pairForm P U h f = 0) :
    ∃ u, Free cuts u ∧ f = eval Gens u := by
  let W := rows T cuts Gens
  have mem : project P U.layer f ∈ W.map (project P U.layer) := by
    apply matrix_mem pos _ _ _ _ zero
    · rintro ⟨h,y⟩ b
      obtain ⟨⟨n,s⟩,rfl⟩ := er.surjective y
      obtain ⟨u,du,de,eq⟩ := pack_mem P S E (rowData er F H) ((h,n),s) b
      exact ⟨_,mem_rows (g := Gens) (c := cuts) (.inr (.inl (h,n))) u du de,eq⟩
    · rintro ⟨h,y⟩ b
      obtain ⟨⟨n,s⟩|n,rfl⟩ := ec.surjective y
      · obtain ⟨u,du,de,eq⟩ := pack_mem P D E (colData ec F H) ((h,n),s) b
        exact ⟨_,mem_rows (g := Gens) (c := cuts) (.inr (.inr (.inl (h,n)))) u du de,eq⟩
      · obtain ⟨u,du,de,eq⟩ := pack_mem (singleton P r) D L (lastData ec F H) ((h,n),()) b
        exact ⟨_,mem_rows (g := Gens) (c := cuts) (.inr (.inr (.inr (h,n)))) u du de,eq⟩
  obtain ⟨y,hy,eq⟩ := mem
  obtain ⟨v,dv,ev⟩ := old_cover P U.layer (f-y)
    (fun x z e => congrArg₂ (· - ·) (df x z e) (hy.1 x z e)) (by rw [map_sub,eq,sub_self])
  have sub : f-y ∈ W := by
    let u : ExactPairIdx K H t → Pt → F := Sum.elim v (fun _ => 0)
    refine ⟨fun x z e => congrArg₂ (· - ·) (df x z e) (hy.1 x z e),u,?_,?_⟩
    · rintro (k|m)
      · exact dv k
      · exact fun _ _ _ => rfl
    · rw [ev,eval_split]; funext x; simp [u]
  have fin := W.add_mem sub hy
  rw [sub_add_cancel] at fin
  exact fin.2

def embed (B : Type) (r : R) : B ↪ B × R :=
  ⟨fun b => (b,r),fun _ _ e => congrArg Prod.fst e⟩

def build : Frame X T (insert j C) cuts H (R × Fin a) F := by
  -- The contraction witnesses of `pair` are independent of its batch placements.
  let Q := pair P U pos (embed _ r) (embed _ r)
  exact {
    sub := Q.sub
    early := by
      rintro (k|n|n|n)
      · exact (P.early k).trans U.layer.sub
      · exact (S).early P.sub
      · exact (D).early P.sub
      · exact (D).early (Subset.refl A)
    g := Gens
    fixed := by
      rintro (k|n|n|n)
      · exact P.fixed k
      · exact pack_fixed P S E (rowData er F H) n
      · exact pack_fixed P D E (colData ec F H) n
      · exact pack_fixed (singleton P r) D L (lastData ec F H) n
    φ := Q.φ
    kill := kill P U r er ec pos
    cover := cover P U r er ec pos
    s := Q.s
    w := Q.w
    v := Q.v
    dw := Q.dw
    dv := Q.dv
    dual := Q.dual
    read := Q.read }
end ExactPair

/-- Pair the residual maps using exactly `t` full batches on each new axis and
three singletons on the second axis, with no unused contraction slots. -/
def exactPair (hr : 0 < Fintype.card R) (ha : a = t * Fintype.card R + 1) :
    Frame X T (insert j C) (exactPairCuts U H t c P.sub) H (R × Fin a) F := by
  let er : Fin t × R ≃ Fin (a-1) := Fintype.equivOfCardEq (by simp [ha])
  let ec : (Fin t × R) ⊕ Fin 3 ≃ Unit ⊕ Unit ⊕ Fin a :=
    Fintype.equivOfCardEq (by simp [ha]; omega)
  exact ExactPair.build P U (Classical.choice (Fintype.card_pos_iff.mp hr)) er ec (by omega)

#check exactPairCuts
#check exactPair
#print axioms exactPair
end SliceCore.Block.Joint.TwoList.AuxPencil
