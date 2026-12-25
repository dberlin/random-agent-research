module

public import DiagonalStep
public import TraceLift

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset Rectangular

variable {I J K F : Type} {X : I → Type} [Field F] {l : ℕ}

/-- The trace condition of Theorem 22: no decoder, and no constraints on the
new values of either factor. In particular this tests the actual supplied list. -/
def Extends (S : ∀ i, Finset (X i)) (T : (∀ i, X i) → F) (p : Fin l → Pattern I) : Prop :=
  ∀ a : Fin l → Finset I → (∀ i, X i) → F, LocalFactors p a →
    (∀ x, (∀ i, x i ∈ S i) → T x = ∑ j, ∏ B ∈ (p j).parts, a j B x) →
    ∃ u : Fin l → Finset I → (∀ i, X i) → F, LocalFactors p u ∧
      (∀ x, T x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
      ∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ S i) → u j B x = a j B x

variable [Fintype I]

theorem Extends.back {S : ∀ i, Finset (X i)} {T : (∀ i, X i) → F} {p : Fin l → Pattern I}
    (h : Extends S T p) (r : Rectangular.Realizes (Rect.keep S T) p) :
    Rectangular.Realizes T p := by
  obtain ⟨f,dep,eq⟩ := r
  obtain ⟨u,d,e,_⟩ := h f dep (fun x hx => by simpa only [Rect.keep, ite_eq_left hx] using eq x)
  exact ⟨u,d,e⟩

structure Cut (I : Type) where
  fixed : Finset I
  ne : fixed.Nonempty
  free : ∃ i, i ∉ fixed

def single (i j : I) (h : i ≠ j) : Cut I := ⟨{i},singleton_nonempty _,j,by simp [h.symm]⟩

def Cut.rest (c : Cut I) := univ \ c.fixed

theorem Cut.diff (c : Cut I) : c.fixed ≠ c.rest := by
  obtain ⟨i,hi⟩ := c.ne
  exact fun e => (mem_sdiff.mp (e ▸ hi : i ∈ c.rest)).2 hi

def Cut.pat (c : Cut I) : Pattern I where
  parts := {c.fixed,c.rest}
  nonempty := by
    intro B h
    rcases mem_insert.mp h with rfl | h
    · exact c.ne
    obtain rfl := mem_singleton.mp h
    obtain ⟨i,hi⟩ := c.free
    exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  unique := by
    intro i
    by_cases h : i ∈ c.fixed
    · refine ⟨c.fixed,by simp [h],fun B hb => ?_⟩
      rcases mem_insert.mp hb.1 with e | e
      · exact e
      · have m := hb.2
        rw [mem_singleton.mp e] at m
        exact ((mem_sdiff.mp m).2 h).elim
    · refine ⟨c.rest,by simp [rest,h],fun B hb => ?_⟩
      rcases mem_insert.mp hb.1 with e | e
      · exact (h (e ▸ hb.2)).elim
      · exact mem_singleton.mp e

theorem Cut.two (c : Cut I) : c.pat.parts.card = 2 := by simp [pat,c.diff]

def Dep (B : Finset I) (f : (∀ i, X i) → F) : Prop :=
  ∀ x y, (∀ i ∈ B, x i = y i) → f x = f y

variable [Fintype J]

def patterns (c : J → Cut I) (k : Fin (Fintype.card J)) := (c ((Fintype.equivFin J).symm k)).pat

def Fixed (c : J → Cut I) (g : J → (∀ i, X i) → F) := ∀ j, Dep (c j).fixed (g j)
def Free (c : J → Cut I) (u : J → (∀ i, X i) → F) := ∀ j, Dep (c j).rest (u j)

def eval (g u : J → (∀ i, X i) → F) (x : ∀ i, X i) := ∑ j, g j x * u j x

private def encode (c : J → Cut I) (g u : J → (∀ i, X i) → F)
    (k : Fin (Fintype.card J)) (B : Finset I) :=
  let j := (Fintype.equivFin J).symm k
  if B = (c j).fixed then g j else u j

private theorem encoded {c : J → Cut I} {g u : J → (∀ i, X i) → F}
    (dg : Fixed c g) (du : Free c u) :
    LocalFactors (patterns c) (encode c g u) ∧ ∀ x, eval g u x =
      ∑ k, ∏ B ∈ (patterns c k).parts, encode c g u k B x := by
  constructor
  · intro k B hb
    let j := (Fintype.equivFin J).symm k
    change B ∈ ({(c j).fixed,(c j).rest} : Finset (Finset I)) at hb
    change Dep B (if B = (c j).fixed then g j else u j)
    rcases mem_insert.mp hb with rfl | e
    · rw [ite_eq_left rfl]; exact dg j
    · rw [mem_singleton.mp e,ite_eq_right (c j).diff.symm]; exact du j
  · intro x
    symm
    refine Fintype.sum_equiv (Fintype.equivFin J).symm _ _ fun k => ?_
    simp [patterns, Cut.pat, encode, Cut.diff, Ne.symm (Cut.diff _)]

theorem decode {c : J → Cut I} {f : Fin (Fintype.card J) → Finset I → (∀ i, X i) → F}
    (hf : LocalFactors (patterns c) f) :
    Fixed c (fun j => f (Fintype.equivFin J j) (c j).fixed) ∧
    Free c (fun j => f (Fintype.equivFin J j) (c j).rest) ∧
    ∀ x, (∑ k, ∏ B ∈ (patterns c k).parts, f k B x) =
      eval (fun j => f (Fintype.equivFin J j) (c j).fixed)
        (fun j => f (Fintype.equivFin J j) (c j).rest) x := by
  refine ⟨fun j => hf _ _ (by simp [patterns,Cut.pat]),
    fun j => hf _ _ (by simp [patterns,Cut.pat]),fun x => ?_⟩
  symm
  refine Fintype.sum_equiv (Fintype.equivFin J) _ _ fun j => ?_
  simp [patterns,Cut.pat,Cut.diff]

variable {S : ∀ i, Finset (X i)} {T : (∀ i, X i) → F} {c : J → Cut I}

theorem Extends.pair (h : Extends S T (patterns c)) {g u : J → (∀ i, X i) → F}
    (dg : Fixed c g) (du : Free c u) (eq : ∀ x, (∀ i, x i ∈ S i) → T x = eval g u x) :
    ∃ g' u', Fixed c g' ∧ Free c u' ∧ (∀ x, T x = eval g' u' x) ∧
      (∀ j x, (∀ i ∈ (c j).fixed, x i ∈ S i) → g' j x = g j x) ∧
      ∀ j x, (∀ i ∈ (c j).rest, x i ∈ S i) → u' j x = u j x := by
  obtain ⟨dep,rep⟩ := encoded dg du
  obtain ⟨f,df,full,pin⟩ := h _ dep (fun x hx => (eq x hx).trans (rep x))
  obtain ⟨a,b,e⟩ := decode df
  refine ⟨_,_,a,b,fun x => (full x).trans (e x),fun j x hx => ?_,fun j x hx => ?_⟩
  · simpa [encode] using pin (Fintype.equivFin J j) (c j).fixed
      (by simp [patterns,Cut.pat]) x hx
  · simpa [encode,(c j).diff.symm] using pin (Fintype.equivFin J j) (c j).rest
      (by simp [patterns,Cut.pat]) x hx

/-- Use one subsystem only. At a one-hole tuple, each unused term still has
at least one retained zero block, even when its fixed block meets the hole. -/
theorem Extends.sublist [Fintype K] {d : K → Cut I} (h : Extends S T (patterns c))
    (e : K → J) (inj : Function.Injective e) (part : ∀ k, c (e k) = d k)
    {g u : K → (∀ i, X i) → F} (dg : Fixed d g) (du : Free d u)
    (eq : ∀ x, (∀ i, x i ∈ S i) → T x = eval g u x)
    (pin : ∀ k i, i ∈ (d k).fixed → ∀ v, v ∈ S i) (r : I) :
    ∃ v, Free d v ∧ ∀ x, (∀ i, i ≠ r → x i ∈ S i) → T x = eval g v x := by
  let G := Function.extend e g 0
  let U := Function.extend e u 0
  have dg' : Fixed c G := by
    intro j
    by_cases hit : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := hit
      rw [show G (e k) = g k from inj.extend_apply _ _ _,part]; exact dg k
    · rw [show G j = 0 from Function.extend_apply' _ _ _ hit]; exact fun _ _ _ => rfl
  have du' : Free c U := by
    intro j
    by_cases hit : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := hit
      rw [show U (e k) = u k from inj.extend_apply _ _ _,part]; exact du k
    · rw [show U j = 0 from Function.extend_apply' _ _ _ hit]; exact fun _ _ _ => rfl
  have rep (x) (hx : ∀ i, x i ∈ S i) : T x = eval G U x := by
    rw [eq x hx]
    refine Fintype.sum_of_injective e inj _ _ (fun j hj => ?_) (fun k => ?_)
    · rw [show G j = 0 from Function.extend_apply' _ _ _ hj, Pi.zero_apply,zero_mul]
    · simp [G,U,inj.extend_apply]
  obtain ⟨a,b,_,db,full,pa,pb⟩ := h.pair dg' du' rep
  refine ⟨fun k => b (e k),fun k => by rw [← part]; exact db _,fun x hx => ?_⟩
  rw [full]
  symm
  refine Fintype.sum_of_injective e inj _ _ (fun j hj => ?_) (fun k => ?_)
  · by_cases hr : r ∈ (c j).fixed
    · rw [pb j x (fun i hi => hx i fun he => (mem_sdiff.mp hi).2 (he.symm ▸ hr)),
        show U j = 0 from Function.extend_apply' _ _ _ hj, Pi.zero_apply,mul_zero]
    · rw [pa j x (fun i hi => hx i fun he => hr (he ▸ hi)),
        show G j = 0 from Function.extend_apply' _ _ _ hj, Pi.zero_apply,zero_mul]
  · rw [pa (e k) x (fun i hi => pin k i (by rwa [part] at hi) _),
      show G (e k) = g k from inj.extend_apply _ _ _]

#check Extends.sublist
#print axioms Extends.sublist
#check Extends.back
#print axioms Extends.back
end SliceCore.Block.Joint.TwoList
