module

public import Service

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

/-- Keep the original sign space throughout. Retired signs are dummy coordinates;
only the physical bits they own are fixed. -/
structure Slice (owner : J → Option I) (orig : Word I → Word J) where
  fixed : Finset I
  read : Word I → Word J
  pinned : ∀ j ∈ bits owner fixed, ∀ x y, read x j = read y j
  free : ∀ j ∉ bits owner fixed, ∀ x, read x j = orig x j

namespace Slice
variable {owner : J → Option I} {orig : Word I → Word J} {f : Word J → Bool} {d : Bool}
  {C : Set (Word I)} {k K u n : ℕ} {c : ℝ} {s t v : Slice owner orig}

omit [Fintype I] [DecidableEq J] in
lemma owned {i : I} {j : J} (e : owner j = some i) (R : Finset I) :
    j ∈ bits owner R ↔ i ∈ R := by simp [bits,e]

def start (owner : J → Option I) (orig : Word I → Word J) : Slice owner orig :=
  ⟨∅,orig,by simp [bits],by intros; rfl⟩

def put (s : Slice owner orig) (R : Finset I) (w : Word J) : Slice owner orig where
  fixed := s.fixed ∪ R
  read x j := if j ∈ bits owner (R \ s.fixed) then w j else s.read x j
  pinned := by
    intro j hj x y
    split
    · rfl
    · rename_i away
      apply s.pinned j
      obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
      rw [owned e] at away ⊢
      grind
  free := by
    intro j hj x
    rw [bits_union,mem_union,not_or] at hj
    have no : j ∉ bits owner (R \ s.fixed) := by
      intro yes
      obtain ⟨i,hi,e⟩ := (mem_filter.mp yes).2
      exact hj.2 ((owned e _).mpr (mem_sdiff.mp hi).1)
    simpa only [ite_eq_right no] using s.free j hj.1 x

def activeOwner (s : Slice owner orig) (j : J) :=
  if j ∈ bits owner s.fixed then none else owner j

lemma chart (s : Slice owner orig) (base : Chart owner univ orig) :
    Chart s.activeOwner univ s.read := by
  constructor
  · intro i hi j e x y
    unfold activeOwner at e
    split at e
    · contradiction
    · rename_i free
      rw [s.free j free,s.free j free]
      exact base.active i hi j e x y
  · intro j hj x y
    by_cases old : j ∈ bits owner s.fixed
    · exact s.pinned j old _ _
    rw [s.free j old,s.free j old]
    apply base.exterior
    intro here
    obtain ⟨i,hi,e⟩ := (mem_filter.mp here).2
    exact hj (mem_filter.mpr ⟨mem_univ _,i,hi,by simp [activeOwner,old,e]⟩)

lemma keep (s : Slice owner orig) (base : Chart owner univ orig) :
    ∀ a b i, i ∈ (univ : Finset I) → a i = b i → ∀ j, s.activeOwner j = some i → orig a j = s.read b j := by
  intro a b i hi eq j e
  unfold activeOwner at e
  split at e
  · contradiction
  · rename_i free
    rw [s.free j free]
    exact (base.active i hi j e a b).mpr eq

lemma service (s : Slice owner orig) (base : Chart owner univ orig)
    (low : ∀ z ∈ C, W f (orig z) ≤ K) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C)
    (fits : ScaleFits u K c) (mass : (1/2:ℝ)^(4*depth u) ≤ density {x | f (s.read x) = d})
    (w : Word J) : Service {x | f (s.read x) = d}
      (fun R => {x | f ((s.put R w).read x) = d}) u := by
  refine (s.chart base).service (s.keep base) low hc hC fits mass (fun R => (s.put R w).read) ?_
  · intro R x j hj
    have absent : j ∉ bits owner (R \ s.fixed) := by
      intro g
      obtain ⟨i,hi,e⟩ := (mem_filter.mp g).2
      have old := (owned e s.fixed).not.mpr (mem_sdiff.mp hi).2
      exact hj (mem_filter.mpr ⟨mem_univ _,i,(mem_sdiff.mp hi).1,by simp [activeOwner,old,e]⟩)
    exact ite_eq_right absent

def live (s : Slice owner orig) (f : Word J → Bool) (d : Bool) := {x | f (s.read x) = d}

def high (s : Slice owner orig) (f : Word J → Bool) (C : Set (Word I)) (k : ℕ) :=
  {x | Reached f (orig '' C) (bits owner s.fixed) k (s.read x)}

def Extends (s t : Slice owner orig) := s.fixed ⊆ t.fixed ∧
  ∀ j ∈ bits owner s.fixed, ∀ x, s.read x j = t.read x j

omit [Fintype I] [DecidableEq J] in
lemma Extends.trans (a : s.Extends t) (b : t.Extends v) : s.Extends v := by
  refine ⟨a.1.trans b.1,fun j hj x => (a.2 j hj x).trans (b.2 j ?_ x)⟩
  obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
  exact (owned e _).mpr (a.1 hi)

omit [Fintype I] in
lemma extends_put (s : Slice owner orig) (R : Finset I) (w : Word J) : s.Extends (s.put R w) := by
  refine ⟨subset_union_left,fun j hj x => ?_⟩
  have g := bits_disjoint owner (show Disjoint s.fixed (R \ s.fixed) from
    disjoint_left.mpr fun _ old fresh => (mem_sdiff.mp fresh).2 old)
  exact (ite_eq_right (disjoint_left.mp g hj)).symm

lemma Extends.jump (h : s.Extends t) (base : Chart owner univ orig)
    {x y : Word I} (hx : x ∈ s.high f C k)
    (eq : SameOff t.fixed x y) :
    y ∈ t.high f C (k + GeodesicConsensus.jump (f (s.read x)) (f (t.read y))) := by
  let A := bits owner s.fixed
  let B := bits owner t.fixed
  have sub : A ⊆ B := by
    intro j hj
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
    exact (owned e _).mpr (h.1 hi)
  have fresh (j) (ne : s.read x j ≠ t.read y j) : j ∈ B \ A := by
    have out : j ∉ A := fun g => ne ((s.pinned j g _ _).trans (h.2 j g _))
    refine mem_sdiff.mpr ⟨?_,out⟩
    by_contra away
    apply ne
    rw [s.free j out,t.free j away]
    by_contra diff
    exact away (base.confined eq j diff)
  have e := Reached.extend hx (show Disjoint A (B \ A) from
    disjoint_left.mpr fun _ old add => (mem_sdiff.mp add).2 old) fresh
  rw [union_sdiff_of_subset sub] at e
  exact e

lemma Extends.project (h : s.Extends t) (base : Chart owner univ orig) {R : Finset I}
    (hr : R ⊆ t.fixed) : spread R (s.high f C k) ⊆ t.high f C k := by
  rintro x ⟨z,hz⟩
  have eq : SameOff t.fixed (pin R z x) x := by
    intro i hi; exact ite_eq_right (fun g => hi (hr g))
  exact Reached.down (h.jump base hz eq) (Nat.le_add_right ..)

lemma Extends.promote (h : s.Extends t) (base : Chart owner univ orig) :
    density (s.live f d) - density (t.live f d) - (1-density (s.high f C k)) ≤
      density (t.high f C (k+1)) := by
  rw [← density_compl]
  refine le_trans (sub_le_sub (mass_drop (s.live f d) (t.live f d)) le_rfl) ?_
  unfold density; rw [← fair_sub]
  apply fair_mono; intro x
  by_cases lost : x ∈ s.live f d \ t.live f d
  · rw [bit_true lost]
    by_cases good : x ∈ s.high f C k
    · have diff : f (s.read x) ≠ f (t.read x) :=
        fun e => lost.2 (show f (t.read x) = d from e.symm.trans lost.1)
      have step := h.jump base good (show SameOff t.fixed x x from fun _ _ => rfl)
      simp only [GeodesicConsensus.jump,ite_eq_right diff] at step
      rw [bit_true step]; exact sub_le_self _ (bit_nonneg _)
    · rw [bit_true (show x ∈ (s.high f C k)ᶜ from good),sub_self]
      exact bit_nonneg _
  · rw [bit_false lost]
    exact (sub_nonpos.mpr (bit_nonneg _)).trans (bit_nonneg _)

lemma put_sign (s : Slice owner orig) (base : Chart owner univ orig) (R : Finset I)
    (a : Word I) : (s.put R (orig a)).live f d = cylinder (s.live f d) R a := by
  have e (x : Word I) : (s.put R (orig a)).read x = s.read (pin R a x) := by
    funext j
    by_cases old : j ∈ bits owner s.fixed
    · exact ((s.extends_put R (orig a)).2 j old x).symm.trans (s.pinned j old _ _)
    change (if j ∈ bits owner (R \ s.fixed) then orig a j else s.read x j) = _
    rw [s.free j old,s.free j old]
    cases own : owner j with
    | none =>
      rw [ite_eq_right (by simp [bits,own])]
      exact base.exterior j (by simp [bits,own]) _ _
    | some i =>
      rw [owned own] at old
      by_cases hi : i ∈ R
      · rw [ite_eq_left ((owned own _).mpr (mem_sdiff.mpr ⟨hi,old⟩))]
        exact (base.active i (mem_univ _) j own _ _).mpr (by simp [pin,hi])
      · rw [ite_eq_right (fun g => hi (mem_sdiff.mp ((owned own _).mp g)).1)]
        exact (base.active i (mem_univ _) j own _ _).mpr (by simp [pin,hi])
  ext x; simp only [live,cylinder,Set.mem_ofPred_eq,e]

/-- A paid block carries an actual original sign, not an arbitrary exception.
All paid signs are witnessed by a single word. -/
def Pays (s : Slice owner orig) (mark : Word J) (n : ℕ) :=
  ∃ P : Finset I, P.card ≤ n ∧ P ⊆ s.fixed ∧
    (∀ j ∈ bits owner (s.fixed \ P), ∀ x, s.read x j = mark j) ∧
    ∃ a, ∀ j ∈ bits owner P, ∀ x, s.read x j = orig a j

variable {mark : Word J}

lemma Pays.put (h : s.Pays mark n) (base : Chart owner univ orig) (R : Finset I) (a : Word I) :
    (s.put R (orig a)).Pays mark (n+R.card) := by
  obtain ⟨P,hp,sub,ok,b,signed⟩ := h
  refine ⟨P ∪ (R \ s.fixed),(card_union_le _ _).trans
    (Nat.add_le_add hp (card_le_card sdiff_subset)),?_,?_,pin s.fixed b a,?_⟩
  · exact union_subset (sub.trans subset_union_left) (sdiff_subset.trans subset_union_right)
  · intro j hj x
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
    change i ∈ (s.fixed ∪ R) \ (P ∪ (R \ s.fixed)) at hi
    have old : i ∈ s.fixed \ P := by grind
    exact ((s.extends_put R _).2 j ((owned e _).mpr (mem_sdiff.mp old).1) x).symm.trans
      (ok j ((owned e _).mpr old) x)
  · intro j hj x
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
    rcases mem_union.mp hi with old | fresh
    · rw [← (s.extends_put R (orig a)).2 j ((owned e _).mpr (sub old)) x,
        signed j ((owned e _).mpr old) x]
      exact (base.active i (mem_univ _) j e _ _).mpr (by simp [pin,sub old])
    · change (if j ∈ bits owner (R \ s.fixed) then orig a j else s.read x j) = _
      rw [ite_eq_left ((owned e _).mpr fresh)]
      exact (base.active i (mem_univ _) j e _ _).mpr (by simp [pin,(mem_sdiff.mp fresh).2])

omit [Fintype I] in
lemma Pays.prescribe (h : s.Pays mark n) (R : Finset I) : (s.put R mark).Pays mark n := by
  obtain ⟨P,hp,sub,ok,b,signed⟩ := h
  refine ⟨P,hp,sub.trans subset_union_left,?_,b,?_⟩
  case refine_2 =>
    intro j hj x
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
    exact ((s.extends_put R mark).2 j ((owned e _).mpr (sub hi)) x).symm.trans (signed j hj x)
  intro j hj x
  obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
  change i ∈ (s.fixed ∪ R) \ P at hi
  by_cases old : i ∈ s.fixed
  · exact ((s.extends_put R mark).2 j ((owned e _).mpr old) x).symm.trans
      (ok j ((owned e _).mpr (mem_sdiff.mpr ⟨old,(mem_sdiff.mp hi).2⟩)) x)
  · exact ite_eq_left ((owned e _).mpr (by grind))

end Slice
end
end GeodesicConsensus
