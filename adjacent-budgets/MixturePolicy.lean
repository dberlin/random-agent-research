module
public import MixtureChecks
public import MixtureLayout

@[expose] public section
namespace Adjacent.Mixture
open Machine Hash Layout Adjacent.Uniform
variable {X : World} {s : X → ℕ} {H : ∀ x, Hash.Field (s x)}

theorem V.prefixWidth (hs : V s) : V (fun x => Hash.prefixWidth (s x)) :=
  ((V.const 2).mul hs.clog).add (hs.height.add (.const 1)).clog

theorem V.fieldWidth (hs : V s) : V (fun x => Hash.fieldWidth (s x)) :=
  hs.prefixWidth.add ((hs.height.mul hs).add (hs.height.mul hs))

private theorem fields (hs : V s) (h : W H) :
    W (fun x => (params _ (H x)).1.1) ∧ W (fun x => (params _ (H x)).1.2) ∧
    W (fun x => (params _ (H x)).2.1) ∧
    (∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (height (s (p y)))),
      V (fun y => (i y).val) → W (fun y => (params _ (H (p y))).2.2.1 (i y))) ∧
    (∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (height (s (p y)))),
      V (fun y => (i y).val) → W (fun y => (params _ (H (p y))).2.2.2 (i y))) := by
  unfold fieldWidth at h
  have head := h.left
  unfold prefixWidth at head
  have code := head.left.cast (b := fun x => Nat.clog 2 (s x) + Nat.clog 2 (s x))
    (fun _ => two_mul _)
  have mat := h.right hs.prefixWidth
  refine ⟨code.left,code.right hs.clog,head.right ((V.const 2).mul hs.clog),?_,?_⟩
  · intro Y p i hi
    exact (mat.left.pull p).block (p.var hs) i hi
  intro Y p i hi
  exact ((mat.right (hs.height.mul hs)).pull p).block (p.var hs) i hi

private theorem branch {a b : X → ℕ} {f g : X → Bool} (ha : V a) (hb : D b)
    (hf : B f) (hg : ∀ ⦃Y : World⦄ (p : Hom Y X), V (fun y => b (p y)) →
      B (fun y => g (p y))) : B (fun x => if a x < b x then f x else g x) := by
  intro c
  apply hb.bind
  intro Y p v
  apply R.byLt (p.var ha) v
  · intro Z q e
    exact ((hf c).pull (p.comp q)).congr fun z => by simp [e z, Hom.comp]
  intro Z q e
  exact ((hg p v c).pull q).congr fun z => by simp [not_lt.mpr (e z)]

private theorem target_word {v : ∀ x, Word (s x)}
    (hs : V s) (hv : W v) (y : W (fun x => Hash.run universal (H x) (v x)))
    (lev : D (fun x => level (H x)))
    (ha : ∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (height (s (p y)))),
      V (fun y => (i y).val) → W (fun y => (params _ (H (p y))).2.2.1 (i y)))
    (hb : ∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (height (s (p y)))),
      V (fun y => (i y).val) → W (fun y => (params _ (H (p y))).2.2.2 (i y))) :
    W (fun x => target universal (H x) (v x)) := by
  intro Y p i hi
  let j : ∀ z, Fin (height (s (p z))) := fun z =>
    ⟨(i z).val - level (H (p z)),lt_of_le_of_lt (Nat.sub_le ..) (i z).isLt⟩
  let g := fun z => hashBit ((params _ (H (p z))).2.2.2 (j z))
    (Hash.run universal (H (p z)) (v (p z)))
  refine branch (g := g) hi (lev.pull p) ((ha p i hi).dot (hv.pull p) (p.var hs)) ?_
  intro Z q l
  exact (hb (p.comp q) (fun z => j (q z)) ((q.var hi).sub l)).dot
    (y.pull (p.comp q)) ((p.comp q).var hs)
private theorem run_target {v : ∀ x, Word (s x)} (hs : V s) (h : W H) (hv : W v) :
    W (fun x => Hash.run universal (H x) (v x)) ∧
    W (fun x => target universal (H x) (v x)) := by
  obtain ⟨hp,hn,hl,ha,hb⟩ := fields hs h
  have y : W (fun x => Hash.run universal (H x) (v x)) :=
    hv.sim hs ((hp.choose hs).add (V.const 1).d) ((hn.choose hs).add (V.const 1).d)
  have lev : D (fun x => level (H x)) := hl.choose (hs.height.add (V.const 1))
  exact ⟨y,target_word (H := H) hs hv y lev ha hb⟩

/-- The verifier is the one used by the physical family: arbitrary simulated
program, two hashes, and either the SAT check or the zero padding test. -/
theorem policy {q : ∀ x, Query (s x)} {w : ∀ x, Witness (s x)} (tag : Fin 2)
    (hs : V s) (hq : W q) (hw : W w) : R (fun x => Compute.policy (s x) tag (q x) (w x)) := by
  have head := hq.cast (b := fun x => fieldWidth (s x) + height (s x))
    (by intro x; unfold header fieldWidth prefixWidth; ring)
  have v := hw.cast (b := fun x => s x + s x) (fun _ => two_mul _)
  have hu : W (fun x => (witnessParts _ (w x)).1) := v.left
  have hz : W (fun x => (witnessParts _ (w x)).2) := v.right hs
  have hH : W (fun x => (queryParts _ (q x)).1) := head.left
  have ht : W (fun x => (queryParts _ (q x)).2) := head.right hs.fieldWidth
  obtain ⟨y,t⟩ := run_target hs hH hu
  unfold Compute.policy Hash.questions
  dsimp only
  apply (t.eq ht hs.height).and
  by_cases e : tag = 1
  · simp only [ite_eq_left e]
    exact hz.eq (fun _ _ _ _ => B.const false) hs
  simp only [ite_eq_right e]
  exact y.sat hz hs

#print axioms policy
end Adjacent.Mixture
