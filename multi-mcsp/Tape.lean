module

public import Execution

@[expose] public section
namespace Multi.Exec

def bitAt (t : List Bool) (i : ℕ) : ℕ := (t[i]?.getD false).toNat

/-- Two tapes, each with a length scalar and a zero-extended bit port. -/
def tapeEnv (t c : List Bool) : Env
  | 0, 0 => t.length
  | 1, i => bitAt t i
  | 2, 0 => c.length
  | 3, i => bitAt c i
  | _, _ => 0

noncomputable section
open scoped Classical

private def tape (v : Check.Data) := encode v.idx v.out v.s

private theorem size_eq (v : Check.Data) :
    inputSize v.out v.s = header v.b v.out.length v.s + v.out.length * v.height := by
  have hb : Fintype.card v.D = v.b := by simpa using Fintype.card_congr v.idx
  have hr : rows v.D = v.height := by simpa [rows] using Fintype.card_congr (rowEquiv v.idx)
  rw [inputSize, hb, hr, header]; omega

private theorem read_tape (v : Check.Data) (i : ℕ) (hi : i < inputSize v.out v.s) :
    bitAt (tape v) i = 1 ↔ encodedBit v.idx v.out v.s i := by
  simp [bitAt, tape, encode, hi]

/-- The payload has the verifier's column-major layout, including its zero padding. -/
theorem payload (v : Check.Data) (i : ℕ) :
    bitAt (encode v.idx v.out v.s) (header v.b v.out.length v.s + i) = v.array v.out i := by
  let j := header v.b v.out.length v.s + i
  change bitAt (tape v) j = _
  have hs := size_eq v
  by_cases hi : j < inputSize v.out v.s
  · have hu : ¬unaryBit v.b v.out.length v.s j := by unfold unaryBit j header; omega
    have he := read_tape v j hi
    rw [encodedBit, or_iff_right hu, and_iff_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left] at he
    change bitAt (tape v) j = 1 ↔ v.array v.out i = 1 at he
    have ht : bitAt (tape v) j ≤ 1 := Bool.toNat_le _
    have ha : v.array v.out i ≤ 1 := by
      unfold Check.Data.array
      split
      · exact Bool.toNat_le _
      · omega
    omega
  · have h : ¬i / v.height < v.out.length := by
      rw [Nat.div_lt_iff_lt_mul (by unfold Check.Data.height; positivity)]
      unfold j at hi; omega
    have hj : (tape v).length ≤ j := by rw [tape, encode_length]; omega
    simp [bitAt, List.getElem?_eq_none hj, Check.Data.array, h]

private theorem read_header (v : Check.Data) (i : ℕ) (hi : i < header v.b v.out.length v.s) :
    bitAt (tape v) i = 1 ↔ unaryBit v.b v.out.length v.s i := by
  rw [read_tape v i (by rw [size_eq]; omega), encodedBit, or_iff_left (by omega)]

private abbrev Context := Check.Data × List Bool
private def ports (x : Context) := tapeEnv (tape x.1) x.2

/-- Count positions whose entire prefix from the field start consists of ones.
    The terminating zero excludes every later position, regardless of the payload. -/
private theorem field {start len : Context → ℕ} (hs : N ports start)
    (bound : ∀ x, start x + len x < header x.1.b x.1.out.length x.1.s)
    (run : ∀ x i, i ≤ len x → (unaryBit x.1.b x.1.out.length x.1.s (start x + i) ↔ i < len x)) :
    N ports len := by
  let n := fun x : Context => (tape x.1).length
  have hn : N ports n := N.read 0 (N.const 0)
  let r := fun (x : Context) (k : Fin (n x)) =>
    ∀ i : Fin (k.val + 1), bitAt (tape x.1) (start x + i.val) = 1
  have hr : P (ext ports n) (fun y => r y.1 y.2) := by
    have hk := (N.idx ports n).add (N.const 1)
    refine hk.all (fun y i => bitAt (tape y.1.1) (start y.1 + i.val) = 1) ?_
    exact (N.read 3 (((hs.up n).up _).add (N.idx _ _))).eq (N.const 1)
  refine (hn.count r hr).congr fun x => ?_
  have hb := bound x
  have hlen : len x ≤ n x := by unfold n tape; rw [encode_length, size_eq]; omega
  trans (Finset.univ.filter fun k : Fin (n x) => k.val < len x).card
  · apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hk
      have hz := h ⟨len x, by omega⟩
      exact (Nat.lt_irrefl _) ((run x _ le_rfl).mp ((read_header _ _ hb).mp hz))
    · intro hk i
      exact (read_header _ _ (by omega)).mpr ((run x i.val (by omega)).mpr (by omega))
  · rw [Fin.card_filter_val_lt]; omega

theorem parseHeader : ∃ eb em es : Expr, ∀ (v : Check.Data) (c : List Bool),
    let ρ := tapeEnv (encode v.idx v.out v.s) c
    eb.eval ρ = v.b ∧ em.eval ρ = v.out.length ∧ es.eval ρ = v.s := by
  have hb : N ports (fun x => x.1.b) := by
    apply field (N.const 0)
    · intro x; unfold header; omega
    · intro x i hi; unfold unaryBit; omega
  have hm : N ports (fun x => x.1.out.length) := by
    apply field (hb.add (N.const 1))
    · intro x; unfold header; omega
    · intro x i hi; unfold unaryBit; omega
  have hs : N ports (fun x => x.1.s) := by
    apply field ((hb.add hm).add (N.const 2))
    · intro x; unfold header; omega
    · intro x i hi; unfold unaryBit header; omega
  obtain ⟨eb,B⟩ := hb
  obtain ⟨em,M⟩ := hm
  obtain ⟨es,S⟩ := hs
  exact ⟨eb,em,es,fun v c => ⟨B (v,c),M (v,c),S (v,c)⟩⟩

private theorem read_column (v : Check.Data) (i : ℕ) (hi : i < v.out.length) (p : v.Row) :
    bitAt (tape v) (header v.b v.out.length v.s + ((rowEquiv v.idx p).val + v.height * i)) = 1 ↔
      v.out[i] p = true := by
  rw [tape, payload, v.array_get v.out ⟨i,hi⟩ (rowEquiv v.idx p)]
  simp [Check.Data.row, readBits]

theorem encode_injective {D : Type} [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
    {out out' : List (Bits D)} {s s' : ℕ} (h : encode idx out s = encode idx out' s') :
    out = out' ∧ s = s' := by
  let v : Check.Data := ⟨D, inferInstance, b, idx, out, s, []⟩
  let w : Check.Data := ⟨D, inferInstance, b, idx, out', s', []⟩
  obtain ⟨_,em,es,H⟩ := parseHeader
  have he : tapeEnv (tape v) [] = tapeEnv (tape w) [] := congrArg (fun t => tapeEnv t []) h
  have hm : out.length = out'.length :=
    (H v []).2.1.symm.trans ((congrArg em.eval he).trans (H w []).2.1)
  have hs : s = s' := (H v []).2.2.symm.trans ((congrArg es.eval he).trans (H w []).2.2)
  refine ⟨List.ext_getElem hm ?_, hs⟩
  intro i hi hi'
  funext p
  apply Bool.eq_iff_iff.mpr
  have a := read_column v i hi p
  have d := read_column w i hi' p
  dsimp only [v,w,tape,Check.Data.height] at a d
  rw [h,hm,hs] at a
  exact a.symm.trans d

end
end Multi.Exec
