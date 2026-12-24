module

public import Generated

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F : Type} [Field F] {A : Finset I}

def Sketch.ident : Sketch A V F where
  act _ := LinearMap.id
  localize _ _ h := h
  split _ _ _ _ _ := rfl

def Sketch.chain (P Q : Sketch A V F) : Sketch A V F where
  act D := (Q.act D).comp (P.act D)
  localize hD _ h := Q.localize hD (P.localize hD h)
  split hD _ _ hf hg := by
    simp only [LinearMap.comp_apply, P.split hD hf hg]
    exact Q.split hD (P.localize Finset.sdiff_subset hf) (P.localize hD hg)

theorem image_chain (P Q : Sketch A V F) {t : ℕ} (G : System A V F t) :
    (P.chain Q).image G = Q.image (P.image G) := rfl

omit [Field F] in
private theorem on_update {D : Finset I} {f : Table I V F} (hf : On D f)
    {s : I} (hs : s ∉ D) (x : I → V) (u : V) : f (Function.update x s u) = f x :=
  hf _ _ fun i hi => Function.update_of_ne (show i ≠ s from fun e => hs (e ▸ hi)) u x

def axisMap (s : I) (u : V) (a : V → F) (D : Finset I) :
    Table I V F →ₗ[F] Table I V F where
  toFun f x := if s ∈ D then f x - a (x s) * f (Function.update x s u) else f x
  map_add' f g := by
    funext x
    by_cases hs : s ∈ D
    · simp only [Pi.add_apply, ite_eq_left hs, mul_add, sub_add_sub_comm]
    · simp [hs]
  map_smul' c f := by
    funext x
    by_cases hs : s ∈ D
    · simp [hs, smul_eq_mul, mul_sub, mul_left_comm c]
    · simp [hs]

/-- Subtract the slice at `u`, scaled along axis `s` by `a`. -/
def project (A : Finset I) (s : I) (u : V) (a : V → F) : Sketch A V F where
  act := axisMap s u a
  localize := by
    intro D _ f hf x y hxy
    by_cases hs : s ∈ D
    · have he : f (Function.update x s u) = f (Function.update y s u) := by
        apply hf
        intro i hi
        by_cases h : i = s
        · simp [h]
        · simp [h, hxy i hi]
      simp [axisMap, hs, hf x y hxy, hxy s hs, he]
    · simpa [axisMap, hs] using hf x y hxy
  split := by
    intro D hD f g hf hg
    funext x
    by_cases hs : s ∈ D
    · have hn : s ∉ A \ D := by simp [hs]
      simp [axisMap, hs, hD hs, on_update hf hn x u, mul_sub, mul_left_comm (f x)]
    · by_cases ha : s ∈ A
      · simp [axisMap, hs, ha, on_update hg hs x u, sub_mul, mul_assoc]
      · simp [axisMap, hs, ha]

theorem project_apply (A : Finset I) (s : I) (u : V) (a : V → F) (D : Finset I)
    (f : Table I V F) (x : I → V) :
    (project A s u a).act D f x =
      if s ∈ D then f x - a (x s) * f (Function.update x s u) else f x := rfl

theorem smaller_sketch (P : Sketch A V F) {S : I → Finset V} (small : P.Small S)
    (s : I) (u : V) (a : V → F) (one : a u = 1) (supp : ∀ v ∉ S s, a v = 0) :
    (P.chain (project A s u a)).Small (Function.update S s ((S s).erase u)) := by
  intro D hD f hf x hx i hi
  change (project A s u a).act D (P.act D f) x ≠ 0 at hx
  rw [project_apply] at hx
  have fits := small hD hf
  have mem : x i ∈ S i := by
    by_contra h
    have hz : P.act D f x = 0 := by
      by_contra hn
      exact h (fits x hn i hi)
    apply hx
    rw [hz]
    split
    · by_cases his : i = s
      · subst i
        rw [supp _ h, zero_mul, sub_zero]
      · have hz' : P.act D f (Function.update x s u) = 0 := by
          by_contra hn
          exact h (by simpa [his] using fits _ hn i hi)
        rw [hz', mul_zero, sub_zero]
    · rfl
  by_cases his : i = s
  · subst i
    rw [Function.update_self, Finset.mem_erase]
    refine ⟨fun he => hx ?_, mem⟩
    rw [ite_eq_left hi, he, one, one_mul, ← he, Function.update_eq_self, sub_self]
  · rwa [Function.update_of_ne his]

#print axioms Sketch.ident
#print axioms image_chain
#print axioms project_apply
#print axioms smaller_sketch
end SliceCore.Block
