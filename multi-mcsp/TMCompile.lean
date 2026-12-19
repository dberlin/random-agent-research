module

public import TMCalc
public import TMControl
public import TMSweep
public import TMSigned

@[expose] public section
namespace Multi.TM
open SignedRepair

/-- A deterministic one-tape transducer. Blank output beyond the last bit is
    required, and acceptance is an absorbing halt, not an observation time. -/
def Prints (f : Bits → Bits) : Prop :=
  ∃ (Q A : Type) (_ : Finite Q) (_ : Finite A) (M : OneTape Q A) (p : ℕ → ℕ),
    Poly p ∧ M.Deterministic ∧
    (∀ (c : OneTape.Cfg Q A) b, M.accept c.q = true → M.step c b = c) ∧
    ∀ x, ∃ k ≤ p (List.length x), ∃ d, M.Run (M.initial x) k d ∧
      M.accept d.q = true ∧ ∀ i, M.output (d.tape i) = (f x)[i]?

theorem Bound.comp {X : Type} {m a : X → ℕ} {p : ℕ → ℕ} (ha : Bound m a) (hp : Poly p) :
    Bound m (fun x => p (a x)) := by
  induction hp with
  | const c => exact .const c
  | arg => exact ha
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | pow h k ih =>
    induction k with
    | zero => simp only [pow_zero]; exact .const 1
    | succ k hk => simp only [pow_succ]; exact hk.mul ih

theorem prints {f : Bits → Bits} (h : C List.length (fun x => [x]) f) : Prints f := by
  obtain ⟨t,ht,bt,_⟩ := h
  obtain ⟨Q,A,hq,ha,S,p,hp,quiet,det,go⟩ := t.sweep
  obtain ⟨Q',A',hq',ha',M,r,hr,hd,halt,sim,_⟩ := S.toTM_exists quiet
  choose k Hk using go
  choose q u H using fun x => (Hk x).2
  have bk : Bound List.length k := ((bt.add (.input _)).comp hp).mono (fun x => (Hk x).1)
  obtain ⟨g,hg,bg⟩ := ((Bound.input List.length).add bk).comp hr
  refine ⟨Q',A',hq',ha',M,g,hg,hd det,halt,fun x => ?_⟩
  obtain ⟨run,acc,out⟩ := H x
  obtain ⟨j,hj,d,reach,stop,mem⟩ := sim x _ _ _ run
  exact ⟨j,hj.trans (bg x),d,reach,stop.trans acc,fun i => (mem i).trans
    ((out i).trans (by rw [ht]))⟩

/-- Guesses can have any length. Soundness is unconditional, while completeness
    and the polynomial clock require only one short accepting guess. -/
theorem guess_np (L : Language) (t : Term) {p : ℕ → ℕ} (hp : Poly p)
    (ht : Bound (fun z : Bits × Bits => z.1.length + z.2.length)
      (fun z => (t.run [z.1,z.2]).2))
    (sound : ∀ n (w : Word n) c, (t.run [List.ofFn w,c]).1 ≠ [] → L n w)
    (complete : ∀ n (w : Word n), L n w →
      ∃ c : Bits, c.length ≤ p n ∧ (t.run [List.ofFn w,c]).1 ≠ []) : NP L := by
  obtain ⟨Q,A,hq,ha,S,r,hr,quiet,yes,no⟩ := t.guessSweep
  obtain ⟨_,_,_,_,M,g,hg,_,_,sim,back⟩ := S.toTM_exists quiet
  obtain ⟨s,a,N,hn⟩ := to_signed M
  let X := {z : Bits × Bits // z.2.length ≤ p z.1.length ∧ (t.run [z.1,z.2]).1 ≠ []}
  let size (z : X) := z.val.1.length
  have bc : Bound size (fun z => z.val.2.length) := ⟨_,hp,fun z => z.property.1⟩
  have bx := Bound.input size
  obtain ⟨v,hv,bv⟩ := ht
  have bt : Bound size (fun z => (t.run [z.val.1,z.val.2]).2) :=
    ((bx.add bc).comp hv).mono (fun z => bv z.val)
  choose k Hk using fun z : X => yes z.val.1 z.val.2 z.property.2
  choose q u H using fun z => (Hk z).2
  have bk : Bound size k := (((bt.add bx).add bc).comp hr).mono fun z => (Hk z).1
  obtain ⟨f,hf,bf⟩ := (bx.add bk).comp hg
  obtain ⟨d,hd⟩ := poly_clock hf
  refine ⟨s,a,d,N,fun n w => ?_⟩
  rw [hn]
  constructor
  · intro h
    obtain ⟨c,hc,ok⟩ := complete n w h
    let z : X := ⟨(List.ofFn w,c),by simpa using hc,ok⟩
    obtain ⟨j,hj,endCfg,reach,stop,_⟩ := sim _ _ _ _ (H z).1
    refine ⟨j,?_,endCfg,reach,stop.trans (H z).2⟩
    have le := (hj.trans (bf z)).trans (hd (size z))
    simpa [size,z] using le
  · intro h
    obtain ⟨_,_,_,run,acc⟩ := back _ _ h
    obtain ⟨c,hc⟩ := no _ _ _ _ run acc
    exact sound n w c hc

end Multi.TM
