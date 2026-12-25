module

public import PrimaryDiagonal
public import TwoListGuardReserve

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {n B k s : ℕ}

namespace RichLayout

/-- Reserve an entire diagonal in each group. All pair labels, including
the baseline, can be placed within the complement in a single group. -/
private theorem labels {P J T V U : Type} [Fintype P] [Fintype V] [Fintype U]
    (e : T ≃ J × U) (j₀ : J) (δ : V → U) (inj : Function.Injective δ)
    (extra : U) (outside : ∀ v, extra ≠ δ v) (p : P)
    (room : Fintype.card P + 1 + Fintype.card V ≤ Fintype.card U) :
    ∃ (out : J → Option V ↪ T) (label : Option P ↪ T),
      (∀ j, e (out j none) = (j₀,extra)) ∧
      (∀ j v, e (out j (some v)) = (j,δ v)) ∧
      (∀ j, label (some p) = out j none) ∧
      ∀ j v q, label (some q) ≠ out j (some v) := by
  let W := {u : U // u ∉ Set.range δ}
  let w : W := ⟨extra,by rintro ⟨v,h⟩; exact outside v h.symm⟩
  have card : Fintype.card W = Fintype.card U - Fintype.card V := by
    exact (Fintype.card_subtype_compl (fun u => u ∈ Set.range δ)).trans
      (congrArg (Fintype.card U - ·) (Fintype.card_congr (Equiv.ofInjective δ inj)).symm)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option P) ≤ Fintype.card W by
      rw [card,Fintype.card_option]; omega)
  let g := f.trans (Equiv.swap (f (some p)) w).toEmbedding
  let label : Option P ↪ T := ⟨fun q => e.symm (j₀,(g q).val),by
    intro x y h
    exact g.injective (Subtype.ext (Prod.mk.inj (e.symm.injective h)).2)⟩
  let diag (j : J) : V ↪ T := ⟨fun v => e.symm (j,δ v),
    fun _ _ h => inj (Prod.mk.inj (e.symm.injective h)).2⟩
  let out (j : J) := (diag j).optionElim (e.symm (j₀,extra)) (by
    rintro ⟨v,h⟩; exact outside v (Prod.mk.inj (e.symm.injective h)).2.symm)
  refine ⟨out,label,fun _ => e.apply_symm_apply _,fun _ _ => e.apply_symm_apply _,?_,?_⟩
  · intro j
    have h : g (some p) = w := Equiv.swap_apply_left _ _
    change e.symm (j₀,(g (some p)).val) = e.symm (j₀,extra)
    rw [h]
  · intro j v q h
    exact (g (some q)).property ⟨v,(Prod.mk.inj (e.symm.injective h)).2.symm⟩

/-- Align every second-axis diagonal, leaving every other embedding alone. -/
private theorem align {X : Axis n → Type} {b : Axis n} (hb : b.val = 1)
    (systems : ∀ d : Late n, Prefix (I := Axis n) Fin.val k B d.val.val)
    (rich : ∀ d, Diagonal (systems d))
    (raw : ∀ d i, (systems d).Y i ↪ X i) (Y : Fin (k^2) ↪ X b) :
    ∃ embed : ∀ d i, (systems d).Y i ↪ X i,
      (∀ d i, i ≠ b → embed d i = raw d i) ∧
      ∀ d z, embed d b ((systems d).p z b) ∈ Set.range Y := by
  have h (d : Late n) := Equiv.Perm.exists_extending_pair
    (fun v => raw d b ((systems d).p ((rich d).diag v) b)) Y
    ((raw d b).injective.comp ((rich d).inject b (by have := d.property; omega))) Y.injective
  choose σ eq using h
  refine ⟨fun d => Function.update (raw d) b ((raw d b).trans (σ d).toEmbedding),
    fun _ _ hi => Function.update_of_ne hi _ _,?_⟩
  intro d z
  obtain ⟨v,hv⟩ := (rich d).spans b hb z
  simp only [Function.update_self,hv]
  exact ⟨v,(eq d v).symm⟩

/-- Insert a spare input letter at `none`, and use the prescribed group
embeddings at the output. -/
private theorem box {I V J : Type} [DecidableEq I] {X : I → Type} {o : I}
    (p : ∀ i, V → X i) (spare : ∀ i, X i)
    (inj : ∀ i, i ≠ o → Function.Injective (p i))
    (away : ∀ i, i ≠ o → ∀ v, spare i ≠ p i v) (out : J → Option V ↪ X o) :
    ∃ φ : J → ∀ i, Option V ↪ X i, (∀ j, φ j o = out j) ∧
      (∀ j i, i ≠ o → φ j i none = spare i) ∧
      ∀ j i, i ≠ o → ∀ v, φ j i (some v) = p i v := by
  have pick (j : J) (i : I) : ∃ f : Option V ↪ X i,
      (∀ h : i = o, h ▸ f = out j) ∧
      (i ≠ o → f none = spare i ∧ ∀ v, f (some v) = p i v) := by
    by_cases hi : i = o
    · subst i; exact ⟨out j,fun _ => rfl,fun h => (h rfl).elim⟩
    let g : V ↪ X i := ⟨p i, inj i hi⟩
    exact ⟨g.optionElim (spare i) (by rintro ⟨v,h⟩; exact away i hi v h.symm),
      fun h => (hi h).elim,fun _ => ⟨rfl,fun _ => rfl⟩⟩
  choose φ atOut rest using pick
  exact ⟨φ,fun j => atOut j o rfl,fun j i h => (rest j i h).1,
    fun j i h => (rest j i h).2⟩

/-- The primary sector uses the output as target. Non-output sectors
need only an injection into grouped point labels; they may repeat across
groups, with at most one occurrence of each point per group. -/
private theorem place {X : Axis n → Type} [∀ i, Fintype (X i)]
    {a b c : Axis n} (ha : a.val = 0) (hb : b.val = 1) (hc : c.val = 2)
    (hn : 3 ≤ n) (j₀ : Fin s)
    (systems : ∀ d : Late n, Prefix (I := Axis n) Fin.val k B d.val.val)
    (rich : ∀ d, Diagonal (systems d))
    (pack : ∀ i, (Option (Late n) × Fin (B*k^increment i.val)) ↪ X i)
    (starRoom : 0 < B*k^increment c.val)
    (keyRoom : Fintype.card (X c) ≤ B*k^increment a.val * k^2)
    (labelRoom : Fintype.card (X a) * Fintype.card (X b) + 1 + k^2 ≤ points k n)
    (code : ∀ d : Late n, X d.val ↪ Fin s × Fin (points k d.val.val))
    (output : Fintype.card (X (Fin.last n)) = s * points k n) :
    ∃ M : Layout X (Fin s) (Late n) a b c (Fin.last n),
      Nonempty (∀ d, Copy (M.sector d) M.star) ∧
      (∀ d, (M.sector d).n ≤ B*k^2) ∧ Nonempty (M.Reserve (Fin (k^2))) := by
  let o := Fin.last n
  let r : Late n := ⟨o,hn⟩
  let P := systems r
  let R := rich r
  have ab : a ≠ b := by simp [Fin.ext_iff,ha,hb]
  have ac : a ≠ c := by simp [Fin.ext_iff,ha,hc]
  have bc : b ≠ c := by simp [Fin.ext_iff,hb,hc]
  have ao : a ≠ o := by simp [o,Fin.ext_iff]; omega
  have bo : b ≠ o := by simp [o,Fin.ext_iff]; omega
  have co : c ≠ o := by simp [o,Fin.ext_iff]; omega
  have lt (i : Axis n) (h : i ≠ o) : i.val < n := by
    have ne : i.val ≠ n := fun e => h (Fin.ext e)
    omega
  let slot (i : Axis n) (d : Option (Late n)) : Fin (B*k^increment i.val) ↪ X i :=
    ⟨fun j => pack i (d,j),fun _ _ h => (Prod.mk.inj ((pack i).injective h)).2⟩
  have unique (i : Axis n) {d e : Option (Late n)} {j l} (h : slot i d j = slot i e l) : d = e :=
    (Prod.mk.inj ((pack i).injective h)).1
  let region (d : Late n) := fun x => x ∈ Set.range (slot a (some d))
  let star := slot c none ⟨0,starRoom⟩
  let raw (d : Late n) (i : Axis n) : (systems d).Y i ↪ X i :=
    let _ := (systems d).finite i
    ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ((systems d).width i))).trans
      (slot i (some d))
  let Y : Fin (k^2) ↪ X b := ⟨fun v => raw r b (P.p (R.diag v) b),
    (raw r b).injective.comp (R.inject b (lt b bo))⟩
  obtain ⟨embed,unchanged,spans⟩ := align hb systems rich raw Y
  have inside (d) (y) : region d (embed d a y) := by
    rw [unchanged d a ab]; exact ⟨_,rfl⟩
  have unstar (d) (y) : embed d c y ≠ star := by
    rw [unchanged d c bc.symm]
    intro h
    have eq : (some d : Option (Late n)) = none := unique c (d := some d) (e := none)
      (j := Fin.castLE ((systems d).width c) (@Fintype.equivFin _ ((systems d).finite c) y))
      (l := ⟨0,starRoom⟩) h
    contradiction
  let S (d : Late n) : Sector X (Fin s) a c := {
    target := d.val
    past := univ.filter fun i => i.val < d.val.val
    ax := mem_filter.mpr ⟨mem_univ _,by have := d.property; omega⟩
    ac := mem_filter.mpr ⟨mem_univ _,by have := d.property; omega⟩
    later := fun h => lt_irrefl _ (mem_filter.mp h).2
    region := region d
    pt := fun z i => embed d i ((systems d).p (code d z).2 i)
    live := fun j z => (code d z).1 = j
    owner := fun _ => ⟨_,rfl⟩
    n := (systems d).n
    cuts := (systems d).cuts
    early := fun j i hi => mem_filter.mpr ⟨mem_univ _,(systems d).early j i hi⟩ }
  obtain ⟨keys⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (X c) ≤
      Fintype.card (Fin (B*k^increment a.val) × Fin (k^2)) by simpa using keyRoom)
  let key : X c ↪ X a × X b := ⟨fun w => (slot a none (keys w).1,Y (keys w).2),by
    intro x y h
    have e := Prod.mk.inj h
    exact keys.injective (Prod.ext ((slot a none).injective e.1) (Y.injective e.2))⟩
  have spareExists (i : Axis n) : ∃ y : P.Y i, i ≠ o → ∀ v, y ≠ P.p (R.diag v) i := by
    by_cases h : i = o
    · exact ⟨(P.populated i).some,fun e => (e h).elim⟩
    obtain ⟨y,hy⟩ := R.spare i (lt i h)
    exact ⟨y,fun _ => hy⟩
  choose y hy using spareExists
  let spare := Function.update (fun i => embed r i (y i)) c star
  let p (i : Axis n) (v : Fin (k^2)) := embed r i (P.p (R.diag v) i)
  have away (i : Axis n) (hi : i ≠ o) (v) : spare i ≠ p i v := by
    by_cases h : i = c
    · subst i; rw [show spare c = star from Function.update_self ..]
      exact (unstar _ _).symm
    rw [show spare i = embed r i (y i) from Function.update_of_ne h _ _]
    exact (embed r i).injective.ne (hy i hi v)
  let e : X o ≃ Fin s × Fin (points k n) := Equiv.ofBijective (code r)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(code r).injective,by
      change Fintype.card (X (Fin.last n)) = Fintype.card (Fin s × Fin (points k n))
      simpa using output⟩)
  obtain ⟨out,label,ex,diag,assigned,reserved⟩ :=
    labels e j₀ R.diag (fun _ _ h => R.inject a (lt a ao) (congrArg (fun z => P.p z a) h))
      R.extra (fun v h => R.outside c hc hn v (congrArg (fun z => P.p z c) h))
      (spare a,spare b) (by simpa using labelRoom)
  obtain ⟨φ,φo,φnone,φsome⟩ := box p spare (fun i hi =>
    (embed r i).injective.comp (R.inject i (lt i hi))) away out
  let M : Layout X (Fin s) (Late n) a b c o := {
    ab, ac, bc, ao, bo, co, star, key
    level := Fin.val
    label := ⟨fun q => label (some q),fun _ _ h => Option.some.inj (label.injective h)⟩
    baseline := label none
    unused := fun _ h => by cases label.injective h
    sector := S
    away := by
      rintro d w ⟨i,hi⟩
      cases unique a (d := some d) (e := none) (j := i) (l := (keys w).1) hi
    disjoint := by
      rintro d t x ⟨i,rfl⟩ ⟨j,h⟩
      exact Option.some.inj (unique a h.symm)
    before := fun _ _ h => (mem_filter.mp h).2
    cover := by
      intro i
      by_cases h : 3 ≤ i.val
      · exact .inr (.inr (.inr ⟨⟨i,h⟩,rfl⟩))
      · simp only [Fin.ext_iff]; omega }
  refine ⟨M,⟨fun d => ?_⟩,fun d => (systems d).cost,⟨?_⟩⟩
  · refine ⟨(systems d).Y,(systems d).populated,_,(systems d).p,embed d,
      fun t => ⟨inside _ _,unstar _ _⟩,fun w => (code d w).2,?_,
      fun _ _ _ => rfl,(systems d).primary⟩
    intro j z w hz hw eq
    exact (code d).injective (Prod.ext (Eq.trans hz (Eq.symm hw)) eq)
  refine {
    primary := r
    target := rfl
    past := fun i hi => mem_filter.mpr ⟨mem_univ _,lt i hi⟩
    φ := φ
    Y := Y
    keyY := fun w => ⟨(keys w).2,rfl⟩
    pointY := fun d => ⟨mem_filter.mpr ⟨mem_univ _,by have := d.property; omega⟩,
      fun w => spans d (code d w).2⟩
    original := ?_
    star := ?_
    shared := ?_
    assigned := ?_
    reserved := ?_
    group := ?_
    diagonal := ?_
    extra := ?_ }
  · intro j v
    change region r (φ j a v)
    cases v with
    | none =>
      rw [φnone j a ao,show spare a = embed r a (y a) from Function.update_of_ne ac _ _]
      exact inside _ _
    | some v => rw [φsome j a ao]; exact inside _ _
  · intro j
    rw [φnone j c co]
    exact Function.update_self ..
  · intro j l
    change φ j o none = φ l o none
    rw [φo,φo]; exact e.injective ((ex j).trans (ex l).symm)
  · intro j
    change label (some (φ j a none,φ j b none)) = φ j o none
    rw [φnone j a ao,φnone j b bo,φo]; exact assigned j
  · intro j v q
    change label (some q) ≠ φ j o (some v)
    rw [φo]; exact reserved j v q
  · intro j l v
    change (e (φ j o (some v))).1 = l ↔ l = j
    rw [φo,diag]; exact eq_comm
  · intro j v i hi
    change embed r i (P.p (e (φ j o (some v))).2 i) = φ j i (some v)
    rw [φo,diag,φsome j i hi]
  · intro j v
    change embed r c (P.p (e (φ j o none)).2 c) ≠ φ j c (some v)
    rw [φo,ex,φsome j c co]
    exact (embed r c).injective.ne (R.outside c hc hn v)

private theorem label_room {C : ℕ} (hc : 0 < C) (hk : C^2 + 1 ≤ k) (hn : 3 ≤ n) :
    (C*k^2)*(C*k^2) + 1 + k^2 ≤ points k n := by
  have kp : 0 < k := by omega
  have k2 : 2 ≤ k^2 := by nlinarith
  have exp : 5 ≤ twicePower n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := prefix_gap (show 2 ≤ j+2 by omega)
    have l := increment_ge (show 2 ≤ j+2 by omega)
    rw [twicePower]; omega
  calc
    _ ≤ (C^2+1)*k^4 := by nlinarith only [k2, Nat.mul_le_mul_right (k^2) k2]
    _ ≤ k*k^4 := Nat.mul_le_mul_right _ hk
    _ = k^5 := by ring
    _ ≤ k ^ twicePower n := Nat.pow_le_pow_right kp exp
    _ ≤ _ := points_lower _ _

end RichLayout

/-- The same widths and threshold as `packed`, with a common diagonal
and an extra output reserved for the simultaneous rank comparison. -/
theorem packed_rich (hn : 3 ≤ n) (hb : 0 < B) (hs : 0 < s)
    (hk : widthFactor n B ^ 2 + 1 ≤ k)
    (systems : ∀ d : Late n, Prefix (I := Axis n) Fin.val k B d.val.val)
    (rich : ∀ d, Diagonal (systems d)) :
    let C := widthFactor n B
    let X := Alphabet C k n s
    let a : Axis n := ⟨0,by omega⟩
    let b : Axis n := ⟨1,by omega⟩
    let c : Axis n := ⟨2,by omega⟩
    let o := Fin.last n
    ∃ M : Layout X (Fin s) (Late n) a b c o,
      Nonempty (∀ d, Copy (M.sector d) M.star) ∧
      (∀ d, (M.sector d).n ≤ C*k^2) ∧
      Fintype.card (X a) ≤ C*k^2 ∧ Fintype.card (X b) ≤ C*k^2 ∧
      Nonempty (X o ≃ Fin s × Fin (points k n)) ∧
      (∀ i, C*k^increment i.val ≤ Fintype.card (X i)) ∧
      Nonempty (M.Reserve (Fin (k^2))) := by
  intro C X a b c o
  have bc : B ≤ C := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
  have ck : C ≤ k := by change C^2+1 ≤ k at hk; nlinarith
  have kp : 0 < k := by omega
  have size (i : Axis n) : Fintype.card (X i) = side C k n s i.val := Fintype.card_fin _
  have wide (i : Axis n) : C*k^increment i.val ≤ Fintype.card (X i) :=
    (side_le kp ck hn hs i.val).trans_eq (size i).symm
  have early (i : Axis n) (hi : i.val < n) : Fintype.card (X i) = C*k^increment i.val := by
    rw [size,side,ite_eq_right hi.ne]
  have xa : Fintype.card (X a) = C*k^2 := early a (by change 0 < n; omega)
  have xb : Fintype.card (X b) = C*k^2 := early b (by change 1 < n; omega)
  have xc : Fintype.card (X c) = C*k^3 := early c hn
  have xo : Fintype.card (X o) = s * points k n := by rw [size,side,ite_eq_left (Fin.val_last _)]
  have space (i : Axis n) : Nonempty ((Option (Late n) × Fin (B*k^increment i.val)) ↪ X i) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,← mul_assoc]
    exact wide i
  have key : Fintype.card (X c) ≤ B*k^increment a.val * k^2 := by
    rw [xc]
    change C*k^3 ≤ B*k^2*k^2
    calc
      _ ≤ k*k^3 := Nat.mul_le_mul_right _ ck
      _ ≤ B*(k*k^3) := Nat.le_mul_of_pos_left _ hb
      _ = _ := by ring
  have lbl : Fintype.card (X a) * Fintype.card (X b) + 1 + k^2 ≤ points k n := by
    rw [xa,xb]
    exact RichLayout.label_room (hb.trans_le bc) hk hn
  have room (d : Late n) : Nonempty (X d.val ↪ Fin s × Fin (points k d.val.val)) := by
    apply Function.Embedding.nonempty_of_card_le
    conv_rhs => rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    by_cases h : d.val = o
    · rw [h]; exact xo.le
    have l : d.val.val < n := by
      have ne : d.val.val ≠ n := fun e => h (Fin.ext e)
      omega
    rw [early _ l]
    exact (prefix_room ck kp ((by decide : 2 ≤ 3).trans d.property)).trans
      (Nat.le_mul_of_pos_left _ hs)
  obtain ⟨M,copies,cost,reserve⟩ := RichLayout.place (X := X) (a := a) (b := b) (c := c)
    rfl rfl rfl hn ⟨0,hs⟩ systems rich (fun i => (space i).some)
    (by positivity) key lbl (fun d => (room d).some) xo
  exact ⟨M,copies,fun d => (cost d).trans (Nat.mul_le_mul_right _ bc),xa.le,xb.le,
    Fintype.card_eq.mp (by simp [xo]),wide,reserve⟩

#check packed_rich
#print axioms packed_rich
end SliceCore.Block.Joint.TwoList
