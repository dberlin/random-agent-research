module

public import TapeVerifier

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical
open Check

/-- Exactly the instance tapes, with at least one requested output. -/
def Valid (t : List Bool) : Prop :=
  ∃ (D : Type) (inst : Fintype D) (b : ℕ) (idx : D ≃ Fin b) (out : List (Bits D)) (s : ℕ),
    out ≠ [] ∧ t = @encode D inst b idx out s

private def Layout (t : List Bool) (b m s : ℕ) : Prop :=
  0 < m ∧ t.length = header b m s + m * (2 * 2^b) ∧
    ∀ i : Fin (header b m s), bitAt t i.val = 1 ↔ unaryBit b m s i.val

private theorem encode_layout (v : Data) (ne : v.out ≠ []) :
    Layout (encode v.idx v.out v.s) v.b v.out.length v.s := by
  have hb : Fintype.card v.D = v.b := by simpa using Fintype.card_congr v.idx
  have hr : rows v.D = v.height := by simpa [rows] using Fintype.card_congr (rowEquiv v.idx)
  have size : inputSize v.out v.s = header v.b v.out.length v.s + v.out.length * v.height := by
    rw [inputSize,hb,hr,header]; omega
  refine ⟨List.length_pos_iff.mpr ne,(encode_length ..).trans size,fun i => ?_⟩
  have hi : i.val < inputSize v.out v.s := by rw [size]; exact i.isLt.trans_le (Nat.le_add_right ..)
  simp [bitAt,encode,hi,encodedBit,not_le.mpr i.isLt]

/-- No payload consistency condition is needed: every full column is a truth table. -/
private theorem Layout.valid {t : List Bool} {b m s : ℕ} (h : Layout t b m s) : Valid t := by
  obtain ⟨pos,size,head⟩ := h
  let rest := t.drop (header b m s)
  let v : Data := ⟨Fin b,inferInstance,b,Equiv.refl _,[],s,[]⟩
  let w := { v with out := v.unpack rest }
  have hr : rest.length = m * v.height := by
    unfold rest
    rw [List.length_drop,size,Nat.add_sub_cancel_left]
  have hp : 0 < v.height := by unfold Data.height; positivity
  have hm : w.out.length = m := by
    change (v.unpack rest).length = m
    rw [Data.unpack_length,hr,Nat.mul_div_cancel _ hp]
  have ne : w.out ≠ [] := List.length_pos_iff.mp (hm.symm ▸ pos)
  obtain ⟨_,len,agree⟩ := encode_layout w ne
  rw [hm] at len agree
  refine ⟨w.D,w.finite,w.b,w.idx,w.out,w.s,ne,List.ext_getElem (size.trans len.symm) ?_⟩
  intro i hi hi'
  apply Bool.eq_iff_iff.mpr
  suffices bitAt t i = 1 ↔ bitAt (encode w.idx w.out w.s) i = 1 by
    simpa [bitAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] using this
  by_cases h : i < header b m s
  · exact (head ⟨i,h⟩).trans (agree ⟨i,h⟩).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have hj : j / v.height < rest.length / v.height := by
    rw [hr,Nat.mul_div_cancel _ hp,Nat.div_lt_iff_lt_mul hp]
    rw [size] at hi
    exact Nat.lt_of_add_lt_add_left hi
  have pay := payload w j
  rw [hm] at pay
  change bitAt (encode w.idx w.out w.s) (header b m s + j) = v.array (v.unpack rest) j at pay
  rw [pay,Data.unpack_array,ite_eq_left hj]
  simp [rest,bitAt]

/-- Saturation cannot make an oversized column fit even once. -/
private theorem capped_size {m : ℕ} (hm : 0 < m) (n k b : ℕ) :
    n = k + m * (2 * min (2^b) (n+1)) ↔ n = k + m * (2 * 2^b) := by
  by_cases h : 2^b ≤ n+1
  · rw [min_eq_left h]
  rw [min_eq_right (le_of_not_ge h)]
  have h₁ := Nat.le_mul_of_pos_left (2 * (n+1)) hm
  have h₂ := Nat.le_mul_of_pos_left (2 * 2^b) hm
  omega

private abbrev Input := List Bool × List Bool
private def tapes (x : Input) := tapeEnv x.1 x.2

private theorem layout_prog {b m s : Input → ℕ} (hb : N tapes b) (hm : N tapes m)
    (hs : N tapes s) : P tapes (fun x => Layout x.1 (b x) (m x) (s x)) := by
  let k := fun x => header (b x) (m x) (s x)
  have hk : N tapes k := ((hb.add hm).add hs).add (N.const 3)
  have hn : N tapes (fun x => x.1.length) := N.read 0 (N.const 0)
  have height := (N.const 2).mul (hb.pow2 (hn.add (N.const 1)))
  have dim := hn.eq (hk.add (hm.mul height))
  have head : P tapes (fun x => ∀ i : Fin (k x),
      bitAt x.1 i.val = 1 ↔ unaryBit (b x) (m x) (s x) i.val) := by
    refine hk.all (fun x i => bitAt x.1 i.val = 1 ↔ unaryBit (b x) (m x) (s x) i.val) ?_
    have i := N.idx tapes k
    have a := hb.up k
    have d := ((hb.add hm).add (N.const 1)).up k
    have z := (hk.sub (N.const 1)).up k
    exact ((N.read 2 i).eq (N.const 1)).iff
      ((i.lt a).or (((a.lt i).and (i.lt d)).or ((d.lt i).and (i.lt z))))
  refine (((N.const 0).lt hm).and (dim.and head)).congr fun x => ?_
  exact and_congr_right fun pos => and_congr (capped_size pos _ _ _) Iff.rfl

/-- Recheck the parsed fields on arbitrary input, including all three separators. -/
theorem valid_prog : ∃ e : Expr, ∀ t c : List Bool, e.eval (tapeEnv t c) = 1 ↔ Valid t := by
  obtain ⟨eb,em,es,parse⟩ := parseHeader
  have field (e : Expr) : N tapes (fun x => e.eval (tapes x)) := ⟨e,fun _ => rfl⟩
  have test : P tapes (fun x => Valid x.1) := by
    refine (layout_prog (field eb) (field em) (field es)).congr ?_
    rintro ⟨t,c⟩
    change Layout t (eb.eval (tapeEnv t c)) (em.eval (tapeEnv t c)) (es.eval (tapeEnv t c)) ↔ Valid t
    refine ⟨Layout.valid,?_⟩
    rintro ⟨D,inst,b,idx,out,s,ne,rfl⟩
    let v : Data := ⟨D,inst,b,idx,out,s,[]⟩
    obtain ⟨B,M,S⟩ := parse v c
    dsimp only [v] at B M S
    rw [B,M,S]
    exact encode_layout v ne
  obtain ⟨e,he⟩ := test
  refine ⟨e, fun t c => ?_⟩
  change e.eval (tapes (t,c)) = 1 ↔ Valid t
  rw [he]; simp

end
end Multi.Exec
