module
public import SudanInput
public import SudanGap

@[expose] public section
noncomputable section
open Finset Sudan.Binary
open scoped Classical
namespace Sudan
variable {V W : Type} {n : ℕ} {s : ℝ}

theorem restrict_trace (e : V ↪ W) {T : Set (Signal W)} {a : Op → Prop} (h : Trace W a n T) :
    ∃ U, Trace V a n U ∧ ∀ g ∈ T, (fun x => g (x.map e)) ∈ U := by
  induction h with
  | start =>
    refine ⟨sources V,.start,?_⟩
    rintro g (⟨c,rfl⟩|⟨w,rfl⟩)
    · exact .inl ⟨c,rfl⟩
    · by_cases hw : ∃ v, e v = w
      · obtain ⟨v,rfl⟩ := hw
        exact .inr ⟨v,by funext x; simp⟩
      · exact .inl ⟨0,by
          funext x; apply hit_false
          intro hx; obtain ⟨v,_,hv⟩ := mem_map.mp hx; exact hw ⟨v,hv⟩⟩
  | step _ hf hg φ al inc ih =>
    obtain ⟨U,hu,h⟩ := ih
    refine ⟨_,.step hu (h _ hf) (h _ hg) φ al inc,?_⟩
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (h _ ho)

theorem Circuit.restrict (e : V ↪ W) {f : Signal W} (c : Circuit n f) :
    Circuit n (fun x => f (x.map e)) := by
  obtain ⟨T,t,h⟩ := c
  obtain ⟨U,u,r⟩ := restrict_trace e t
  exact ⟨U,u,r _ h⟩

def restrictTable (e : V ↪ W) (t : {t : Table W // Small s t}) : {t : Table V // Small s t} :=
  ⟨fun x => t.val (x.map e),by
    obtain ⟨t,n,le,f,c,τ,rfl⟩ := t
    exact ⟨n,le,_,c.restrict e,τ,rfl⟩⟩

def Randomized.restrict (R : Randomized W s) (e : V ↪ W) : Randomized V s :=
  ⟨R.dist.map (restrictTable e)⟩

variable {C N : ℕ} {D : Law (Finset (Grid (F N)))}

def positives (h : Active C N) := (yes (F N) (2*width C N)).map (pad h.1)

theorem positives_all (h : Active C N) : (positives h).pr (fGS C) = 1 := by
  change (yes (F N) (2*width C N)).pr (fGS C ∘ pad h.1) = 1
  rw [fGS_pad h]; exact yes_all

theorem negatives (h : Active C N) :
    (D.map (pad h.1)).pr (fGS C) = D.pr (Accept (2*width C N)) :=
  congrArg D.pr (fGS_pad h)

theorem randomized_gap {k : ℕ} {B : ℝ} (b : Balance C (order N) (width C N) k B)
    (rob : RobustSunflower C) (h : Active C N) (hy : ProductLaw (bias (width C N)) D)
    (A : Randomized (Fin N) s) :
    A.avg (positives h) - A.avg (D.map (pad h.1)) ≤ 1/(B-1) + s*(1/B^k) :=
  Randomized.gap b rob (Binary.size h.1) hy (A.restrict (coord h.1))

theorem deterministic_gap {k : ℕ} {B : ℝ} (b : Balance C (order N) (width C N) k B)
    (rob : RobustSunflower C) (h : Active C N) (hy : ProductLaw (bias (width C N)) D)
    {f : Signal (Fin N)} (c : Circuit n f) (τ : ℝ) :
    (positives h).pr (fun x => τ ≤ f x) - (D.map (pad h.1)).pr (fun x => τ ≤ f x) ≤
      1/(B-1) + n*(1/B^k) := separation b rob (Binary.size h.1) hy (c.restrict (coord h.1)) τ

end Sudan
