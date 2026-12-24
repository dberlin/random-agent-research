module

public import OriginSymmetry
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset

variable {I : Type} [DecidableEq I]

/-- A shortest monochromatic Johnson path to a disjoint triple. -/
def Good (f : Finset I → Bool) (X : Finset I) : Prop :=
  ∃ Y Z W : Finset I, Y.card = 3 ∧ Z.card = 3 ∧ W.card = 3 ∧
    (X \ Y).card = 1 ∧ (Y \ Z).card = 1 ∧ (Z \ W).card = 1 ∧ Disjoint X W ∧
    f X = f Y ∧ f X = f Z ∧ f X = f W

noncomputable section
open scoped Classical

def starts [Fintype I] (f : Finset I → Bool) :=
  (powersetCard 3 univ).filter (Good f)

namespace Check

def raw (x : ℕ) : Finset (Fin 7) := univ.filter fun i => (sites x).testBit i.val

private theorem sizes : (List.range 35).all (fun x => (raw x).card == 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem pairs : (List.range 35).all (fun x => (List.range 35).all fun y =>
    (decide (raw x = raw y) == decide (x = y)) &&
    (!step x y || (raw x \ raw y).card == 1) &&
    (!(sites x &&& sites y == 0) || decide (Disjoint (raw x) (raw y))) ) = true := by
  decide +kernel

lemma raw_size {x : ℕ} (hx : x < 35) : (raw x).card = 3 :=
  eq_of_beq (List.all_eq_true.mp sizes x (List.mem_range.mpr hx))

private lemma pair {x y : ℕ} (hx : x < 35) (hy : y < 35) :
    (raw x = raw y ↔ x = y) ∧ (step x y → (raw x \ raw y).card = 1) ∧
    (sites x &&& sites y == 0 → Disjoint (raw x) (raw y)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pairs x (List.mem_range.mpr hx)) y
    (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨by simpa using h.1.1,fun e => ?_,fun e => ?_⟩
  · exact h.1.2.resolve_left (by simp [e])
  · exact h.2.resolve_left (by simp [e])

variable {e : Fin 7 → I} {f : Finset I → Bool} {x : ℕ}

def triple (e : Fin 7 → I) (x : ℕ) := (raw x).image e

lemma triple_size (inj : Function.Injective e) (hx : x < 35) : (triple e x).card = 3 :=
  (card_image_of_injective _ inj).trans (raw_size hx)

private lemma move_size (inj : Function.Injective e) {y : ℕ} (hx : x < 35) (hy : y < 35)
    (s : step x y) : (triple e x \ triple e y).card = 1 := by
  unfold triple
  rw [← image_sdiff _ _ inj,card_image_of_injective _ inj]
  exact (pair hx hy).2.1 s

/-- Normalize either pole colour to true. -/
def labels (e : Fin 7 → I) (f : Finset I → Bool) (c : Bool) (x : ℕ) := f (triple e x) == c

private lemma uncolour {a b c : Bool} (h : (a == c) = (b == c)) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma transfer (inj : Function.Injective e) (hx : x < 35) {c : Bool}
    (ok : origin (labels e f c) x) : Good f (triple e x) := by
  obtain ⟨y,z,w,path,xy,xz,xw⟩ := ok
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at path
  obtain ⟨⟨⟨⟨⟨⟨hy,hz⟩,hw⟩,a⟩,b⟩,d⟩,last⟩ := path
  refine ⟨triple e y,triple e z,triple e w,triple_size inj hy,triple_size inj hz,
    triple_size inj hw,move_size inj hx hy a,move_size inj hy hz b,move_size inj hz hw d,
    ?_,uncolour xy,uncolour xz,uncolour xw⟩
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  obtain ⟨s,hs,eq⟩ := mem_image.mp hj
  exact disjoint_left.mp ((pair hx hw).2.2 last) hr (inj eq ▸ hs)

private def act (a : Action) (ha : a ∈ actions) (i : Fin 7) : Fin 7 :=
  ⟨site a i,(site_ok ha i i.isLt).1⟩

private lemma act_inj {a : Action} (ha : a ∈ actions) : Function.Injective (act a ha) := by
  intro i j eq
  have h : site a i = site a j := congrArg Fin.val eq
  exact Fin.ext ((site_ok ha i i.isLt).2.symm.trans ((congrArg (back a) h).trans (site_ok ha j j.isLt).2))

private lemma relabel {a : Action} (ha : a ∈ actions) (hx : x < 20) :
    triple (e ∘ act a ha) x = triple e (move a x) := by
  have eq : (raw x).image (act a ha) = raw (move a x) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,((move_ok ha x hx).2.2.2 i i.isLt).trans (mem_filter.mp hi).2⟩
    · have lt := (move_ok ha x hx).1
      rw [card_image_of_injective _ (act_inj ha),raw_size (by omega : x < 35),
        raw_size (by omega : move a x < 35)]
  unfold triple
  rw [← image_image,eq]

theorem blocked_count [Fintype I] (inj : Function.Injective e) {c : Bool}
    (red : labels e f c 0 = true) (red' : labels e f c 1 = true)
    (h : blocked (labels e f c)) : 18 ≤ (starts f).card := by
  obtain ⟨m,hm,a,ha,inner⟩ := represented _ red red' h
  let p := e ∘ act a ha
  have pinj := inj.comp (act_inj ha)
  have ok := certified (m := m) (labels p f c) hm (by
    intro i hi
    unfold labels p
    rw [relabel ha hi]
    exact inner i hi)
  let S := (range 35).filter (origin (labels p f c))
  have many : 18 ≤ S.card := by simpa [S,← sum_filter] using ok
  have sub : S.image (triple p) ⊆ starts f := by
    intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    obtain ⟨lt,good⟩ := mem_filter.mp hi
    have b := mem_range.mp lt
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,triple_size pinj b⟩,transfer pinj b good⟩
  have distinct : Set.InjOn (triple p) S := by
    intro i hi j hj eq
    exact (pair (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)).1.mp
      (image_injective pinj eq)
  exact many.trans ((card_image_iff.mpr distinct).symm.le.trans (card_le_card sub))

end Check
end
end GeodesicConsensus.Origins
