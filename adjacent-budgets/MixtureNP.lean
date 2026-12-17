module
public import MixturePolicy
public import MixturePrinter

@[expose] public section
namespace Adjacent.Mixture
open Hash Layout Adjacent.Uniform Reverse
variable {X : World} {s : X → ℕ} {u : ∀ x, Word (Reverse.length (s x))}

private theorem bucket {w : ∀ x, Word (s x)} {t : ∀ x, Raw (s x)}
    (hs : V s) (hw : W w)
    (hm : ∀ ⦃Y : World⦄ (p : Hom Y X) (j : ∀ y, Fin (height (s (p y)))),
      V (fun y => (j y).val) → W (fun y => (t (p y)).1.1 (j y)))
    (ht : W (fun x => (t x).2))
    (i : ∀ x, Fin (height (s x)+1)) (hi : V (fun x => (i x).val)) :
    R (fun x => let h := Nat.le_of_lt_succ (i x).isLt
      survives h (w x) (trim h (t x)).1) := by
  let le := fun x => Nat.le_of_lt_succ (i x).isLt
  have lhs : W (fun x => project (le x) (t x).1.1 (w x)) := by
    intro Y p j hj
    exact (hm p (fun y => (j y).castLE (le (p y))) hj).dot (hw.pull p) (p.var hs)
  have rhs := (ht.cast (b := fun x => (i x).val + (height (s x) - (i x).val))
    (fun x => (Nat.add_sub_of_le (le x)).symm)).left
  exact lhs.eq rhs hi

private theorem labels_eq {A B : Type} {v : Fin 2 × A × B} {tag : Fin 2} {i : A} {j : B} :
    (finTwoEquiv v.1 = finTwoEquiv tag ∧ v.2.1 = i ∧ v.2.2 = j) ↔ v = (tag,i,j) := by
  constructor
  · exact fun ⟨a,b,c⟩ => Prod.ext (finTwoEquiv.injective a) (Prod.ext b c)
  rintro rfl
  exact ⟨rfl,rfl,rfl⟩

private theorem at_label (tag : Fin 2) (hs : V s) (hu : W u)
    (i : ∀ x, Levels (s x)) (hi : V (fun x => (i x).val))
    (j : ∀ x, Fin (2*s x)) (hj : V (fun x => (j x).val)) :
    R (fun x => (Reverse.pack _ (u x)).2.2 = labels _ tag (i x) (j x) ∧
      Buckets.asks (Compute.policy (s x) tag (Reverse.pack _ (u x)).1)
        (Reverse.pack _ (u x)).2.1 (i x) (j x)) := by
  have w := (V.const 2).mul hs
  have levels := w.height.add (V.const 1)
  obtain ⟨hq,hm,ht,hb,hl,hj'⟩ := layout hs hu
  apply R.and
  · have tag_ok := hb (finTwoEquiv tag)
    have level_ok := hl.eq (W.label levels hi) levels.clog
    have index_ok := hj'.eq (W.label w hj) w.clog
    exact (tag_ok.and (level_ok.and index_ok)).congr (fun x => labels_eq
      (v := (Reverse.pack _ (u x)).2.2) (tag := tag)
      (i := label (height (2*s x)+1) (i x).val) (j := label (2*s x) (j x).val))
  unfold Buckets.asks
  dsimp only
  apply R.word
  intro C k v hv
  apply (policy tag (k.var hs) (hq.pull k) hv).and
  apply R.and
  · exact bucket (t := fun c => (Reverse.pack _ (u (k c))).2.1)
      (k.var w) hv (fun _ d => hm (k.comp d)) (ht.pull k)
      (fun c => i (k c)) (k.var hi)
  exact hv (ident C) (fun c => j (k c)) (k.var hj) true

private theorem bits_for (tag : Fin 2) (hs : V s) (hu : W u) :
    R (fun x => ∃ (i : Levels (s x)) (j : Fin (2*s x)),
      (Reverse.pack _ (u x)).2.2 = labels _ tag i j ∧
      Buckets.asks (Compute.policy (s x) tag (Reverse.pack _ (u x)).1) (Reverse.pack _ (u x)).2.1 i j) := by
  have w := (V.const 2).mul hs
  have levels := w.height.add (V.const 1)
  apply R.ex levels
  intro Y p i hi
  apply R.ex (p.var w)
  intro Z q j hj
  exact at_label tag ((p.comp q).var hs) (hu.pull (p.comp q)) (fun z => i (q z)) (q.var hi) j hj

/-- Both verifier tags are represented by a single printer, with the exact
canonical labels of the decision mixture, not just an agreement on YES seeds. -/
theorem accepts_relation (hs : V s) (hu : W u) : R (fun x => accepts (s x) (u x)) := by
  apply ((bits_for 0 hs hu).or (bits_for 1 hs hu)).congr
  intro x
  constructor
  · exact fun h => h.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
  rintro ⟨t,e⟩
  fin_cases t
  · exact Or.inl e
  exact Or.inr e

private theorem at_stage {n : X → ℕ} {v : ∀ x, Word (n x)}
    (hs : V s) (hn : V n) (hv : W v) :
    R (fun x => ∃ h : Reverse.length (s x) = n x,
      accepts (s x) (castWord h.symm (v x))) := by
  have guard := hs.length.eq hn
  let P := fun x => ∃ h : Reverse.length (s x) = n x, accepts (s x) (castWord h.symm (v x))
  have both : R (fun x => Reverse.length (s x) = n x ∧ P x) := by
    apply guard.guard
    intro Y p e
    have h := accepts_relation (p.var hs) ((hv.pull p).cast (fun y => (e y).symm))
    exact h.congr fun y => ⟨fun z => ⟨e y,z⟩,fun ⟨_,z⟩ => z⟩
  exact both.congr fun _ => ⟨And.right,fun h => ⟨h.choose,h⟩⟩

/-- There is one fixed four-stack program and one polynomial clock for the
entire language, including non-stage lengths and malformed query encodings. -/
theorem language_np : DistNP.NP Reverse.language := by
  apply uniform_printer
  let P := fun (z : primary) (i : Fin (z.1+1)) =>
    ∃ h : Reverse.length i.val = z.1, accepts i.val (castWord h.symm z.2)
  have bounded : R (X := primary) (fun z => ∃ i, P z i) := by
    apply R.ex (input_size.add (.const 1))
    intro Y p i hi
    exact at_stage hi (p.var input_size) (input_word.pull p)
  apply bounded.congr
  intro z
  constructor
  · exact fun ⟨i,h⟩ => ⟨i.val,h⟩
  rintro ⟨s,h,yes⟩
  have le : s ≤ z.1 := h ▸ Reverse.length_strict.id_le s
  exact ⟨⟨s,Nat.lt_succ_of_le le⟩,h,yes⟩

#print axioms accepts_relation
#print axioms language_np
end Adjacent.Mixture
