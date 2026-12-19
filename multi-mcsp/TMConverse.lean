module

public import TapeVerifier
public import OutputProg

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical
open SignedRepair (Language Poly Word)

/-- A single expression verifies words with polynomially bounded certificates. -/
def WordNP (L : Language) : Prop :=
  ∃ e : Expr, ∃ p, Poly p ∧ ∀ n (w : Word n), L n w ↔ ∃ c : List Bool,
    c.length ≤ p n ∧ e.eval (tapeEnv (List.ofFn w) c) = 1

private abbrev Request := (Σ n, Word n) × List Bool

private def source (x : Request) := tapeEnv (List.ofFn x.1.2) x.2

private def emitted (wri : Writer) (x : Request) := (wri.run (input x.1.2)).1.reverse

/-- The writer sees the source word alone, with a constant length port. -/
private theorem sourcePorts : Ports source (fun x => input x.1.2) := by
  intro j Y f ρ k h i hi
  match j with
  | 0 =>
    refine (N.read (k+0) (N.const 0)).congr fun y => ?_
    rw [h y 0]; simp [source,tapeEnv,input]
  | 1 =>
    refine (N.read (k+1) hi).congr fun y => ?_
    rw [h y 1]
    by_cases a : i y < (f y).1.1 <;> simp [source,tapeEnv,bitAt,input,a]
  | _ + 2 => exact (N.const 0).congr fun _ => rfl

private theorem emittedLength (wri : Writer) : N source (fun x => (emitted wri x).length) :=
  (sourcePorts.eval wri.length).congr fun _ => by simp [emitted,Writer.correct]

/-- Supply the computed address as the writer's pushed index, even when the
    verifier and the writer have both introduced local bindings. -/
private theorem writerBit (wri : Writer) {Y : Type} {f : Y → Request} {ρ : Y → Env}
    {k : ℕ} (h : Under ρ source f k) {i : Y → ℕ} (hi : N ρ i) :
    N ρ (fun y => wri.bit.eval (push (fun _ => i y) (input (f y).1.2))) := by
  refine Ports.eval (Δ := fun y => push (fun _ => i y) (input (f y).1.2)) ?_ wri.bit
  intro j Z g η l hl a ha
  cases j with
  | zero => exact hl.lift hi
  | succ j =>
    refine sourcePorts j (fun z => f (g z)) η (l+k) ?_ a ha
    intro z m
    rw [Nat.add_assoc,hl z,h (g z)]

private theorem emittedBit (wri : Writer) (x : Request) (i : ℕ) :
    (if i < (emitted wri x).length ∧ wri.bit.eval (push (fun _ => i) (input x.1.2)) = 1
      then 1 else 0) = bitAt (emitted wri x) i := by
  simp only [emitted,Writer.correct,List.length_map,List.length_range,bitAt]
  by_cases hi : i < wri.length.eval (input x.1.2)
  · by_cases hb : wri.bit.eval (push (fun _ => i) (input x.1.2)) = 1 <;> simp [hi,hb]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)]
    simp [hi]

private theorem verifierPorts (wri : Writer) :
    Ports source (fun x => tapeEnv (emitted wri x) x.2) := by
  intro j Y f ρ k h i hi
  have len := h.lift (emittedLength wri)
  match j with
  | 0 =>
    refine ((hi.eq (N.const 0)).ite len (N.const 0)).congr fun y => ?_
    cases i y <;> simp [tapeEnv]
  | 1 =>
    have hb := (writerBit wri h hi).eq (N.const 1)
    refine N.congr ((hi.lt len).and hb) fun y => ?_
    change _ = bitAt (emitted wri (f y)) (i y)
    rw [← emittedBit]; congr
  | j + 2 =>
    refine (N.read (k+(j+2)) hi).congr fun y => ?_
    rw [h y (j+2)]
    match j with
    | 0 => cases i y <;> rfl
    | 1 => rfl
    | _ + 2 => rfl

/-- Check the actual instance bound; the uniform source bound can be larger. -/
private theorem guardedVerifier (wri : Writer) (v : Expr) :
    ∃ e : Expr, ∀ x : Request, e.eval (source x) = 1 ↔
      x.2.length ≤ (emitted wri x).length^2 ∧ (v.run (tapeEnv (emitted wri x) x.2)).1 = 1 := by
  have cert : N source (fun x => x.2.length) := N.read 2 (N.const 0)
  have valid := cert.le ((emittedLength wri).pow 2)
  obtain ⟨e,he⟩ := valid.and (((verifierPorts wri).eval v).eq (N.const 1))
  refine ⟨e,fun x => ?_⟩
  rw [he,Expr.correct]; simp

theorem word_of_reduction {L : Language} (wri : Writer)
    (h : ∀ n (w : Word n), ∃ (D : Type) (inst : Fintype D) (b : ℕ) (idx : D ≃ Fin b)
      (out : List (Bits D)) (s : ℕ), out ≠ [] ∧
        (wri.run (input w)).1.reverse = @encode D inst b idx out s ∧
        (L n w ↔ @realizes D out s)) : WordNP L := by
  obtain ⟨v,_,_,verify⟩ := inNP
  obtain ⟨e,he⟩ := guardedVerifier wri v
  obtain ⟨p,hp,bound⟩ := wri.polynomial
  refine ⟨e,_,hp.pow 2,fun n w => ?_⟩
  obtain ⟨D,inst,b,idx,out,s,ne,hw,hl⟩ := h n w
  have hv := (verify D idx out s ne).1
  rw [← hw] at hv
  rw [hl,hv]
  constructor
  · rintro ⟨c,hc,ok⟩
    refine ⟨c,hc.trans (Nat.pow_le_pow_left ?_ 2),(he (⟨n,w⟩,c)).mpr ⟨hc,ok⟩⟩
    rw [List.length_reverse]
    exact (bound n _ (input_bound w)).1
  · rintro ⟨c,_,ok⟩
    exact ⟨c,(he (⟨n,w⟩,c)).mp ok⟩

end
end Multi.Exec
