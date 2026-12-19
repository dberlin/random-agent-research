module

public import TMCompile
public import TMWriter
public import TMLanguage

@[expose] public section
namespace Multi.TM
open SignedRepair
open Exec (Expr Writer WordNP tapeEnv)

/-- The exact value of any word expression on the two raw input ports can
    be printed in unary by a deterministic polynomial-time one-tape machine. -/
theorem expression_simulation (e : Expr) :
    ∃ f : Bits → Bits, Prints f ∧ ∀ x c, f (pair x c) = unary (e.run (tapeEnv x c)).1 := by
  exact ⟨_,prints (expression_term e),fun x c => by rw [unpair_pair]⟩

def emitted (w : Writer) (x : Bits) := (w.run (wordEnv x)).1.reverse

theorem writer_simulation (w : Writer) : Prints (emitted w) := prints (writer_term w)

theorem word_to_tape {L : Language} (h : WordNP L) : NP L := by
  obtain ⟨e,p,hp,h⟩ := h
  obtain ⟨t,ht,ok⟩ := certificate_term e hp
  refine guess_np L t hp ht (fun n w c hc => ?_) (fun n w hl => ?_)
  · obtain ⟨hs,hv⟩ := (ok _ _).mp hc
    exact (h n w).mpr ⟨c,by simpa using hs,hv⟩
  · obtain ⟨c,hs,hv⟩ := (h n w).mp hl
    exact ⟨c,hs,(ok _ _).mpr ⟨by simpa using hs,hv⟩⟩

end Multi.TM
