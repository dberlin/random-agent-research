module
public import Common
public import ReverseWork
public import IdentitySampler

@[expose] public section
namespace Adjacent.Common
open Filter Layout Protocol Machine DistNP
variable {b e : ℕ}

theorem decision_forward (hb : 0 < b) (h : E₀ b) : Inclusion := by
  obtain ⟨e,A,sub,win⟩ := h
  intro L np D
  obtain ⟨P,t,fit,success⟩ := Forward.distributional_decision A hb win np D
  exact ⟨t,_,.fromSelector sub P fit,success⟩

theorem decision_reverse (hb : 0 < b) (np : NP Reverse.language) (h : Inclusion) : E₀ b := by
  obtain ⟨e,A,sub,correct⟩ := h _ np IdentitySampler.uniform
  obtain ⟨t,fit⟩ := MaskWriter.poly (Reverse.poly_coins e) (Reverse.poly_work e) b
  exact ⟨t,_,.fromDecision sub fit, MaskWriter.success _ .eventual hb 0 fit
    (Eventually.of_forall (Reverse.accurate A correct))⟩

theorem inversion_forward (hb : 0 < b) (kind : Frequency) (h : SolvesAt kind b 1)
    (f : FiniteMaps.Map) : Breakable kind f := by
  obtain ⟨e,A,sub,win⟩ := h
  obtain ⟨I,t,o,r,fit,long,inv⟩ := Forward.selector_to_inverter A f kind hb win
  exact ⟨o,t,_,r,.fromSelector sub I fit,long,inv⟩

theorem inversion_reverse (hb : 0 < b) (kind : Frequency) (p d : ℕ)
    (hi : ComputableLength Hash.inputBits) (ho : ComputableLength Hash.outputBits)
    (run : ∀ n x, output p n (List.ofFn x) (fun _ => false) (clock d n) =
      some (List.ofFn (ProductLift.eval n x)))
    (h : Breakable kind (ProductLift.package p d hi ho run)) : SolvesAt kind b 1 := by
  obtain ⟨o,e,I,c,sub,long,win⟩ := h
  obtain ⟨t,fit⟩ := MaskWriter.poly (ProductLift.poly_coins e c) (ProductLift.poly_work e c) b
  exact ⟨t,_,.fromInverse sub long fit,MaskWriter.success _ kind hb 1 fit
    (ProductLift.accurate e c I kind win)⟩

theorem absence_io (hb : 0 < b) (h : E₁ b) : ¬∃ f, InfinitelyOftenOneWay f := by
  rintro ⟨f,hard⟩
  exact (io_duality f).mp (inversion_forward hb .eventual h f) hard

theorem absence_ordinary (hb : 0 < b) (h : I₁ b) : ¬∃ f, OneWay f := by
  rintro ⟨f,hard⟩
  exact (ordinary_duality f).mp (inversion_forward hb .infinitelyOften h f) hard

/-- The same preimage family suffices in the two reverse implications. -/
theorem inversion_iff (hb : 0 < b)
    (hi : ComputableLength Hash.inputBits) (ho : ComputableLength Hash.outputBits)
    (program : ∃ p d, ∀ n x, output p n (List.ofFn x) (fun _ => false) (clock d n) =
      some (List.ofFn (ProductLift.eval n x))) :
    (E₁ b ↔ ¬∃ f, InfinitelyOftenOneWay f) ∧ (I₁ b ↔ ¬∃ f, OneWay f) := by
  obtain ⟨p,d,run⟩ := program
  refine ⟨⟨absence_io hb,fun h => inversion_reverse hb .eventual p d hi ho run ?_⟩,
    ⟨absence_ordinary hb,fun h => inversion_reverse hb .infinitelyOften p d hi ho run ?_⟩⟩
  · exact (io_duality _).mpr (fun bad => h ⟨_,bad⟩)
  exact (ordinary_duality _).mpr (fun bad => h ⟨_,bad⟩)

#print axioms decision_forward
#print axioms decision_reverse
#print axioms inversion_forward
#print axioms inversion_reverse
#print axioms inversion_iff
end Adjacent.Common
