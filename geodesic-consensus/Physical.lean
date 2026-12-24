module

public import Movement

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

/-- The bits allocated to a set of blocks. The exterior has owner `none`. -/
def bits (owner : J → Option I) (R : Finset I) :=
  univ.filter fun j => ∃ i ∈ R, owner j = some i

variable {owner : J → Option I} {S R U : Finset I}

omit [Fintype I] in
lemma bits_union (owner : J → Option I) (S R : Finset I) :
    bits owner (S ∪ R) = bits owner S ∪ bits owner R := by
  ext j; simp [bits]; grind

omit [Fintype I] [DecidableEq J] in
lemma bits_disjoint (owner : J → Option I) (dis : Disjoint S R) :
    Disjoint (bits owner S) (bits owner R) := by
  refine disjoint_left.mpr fun j h g => ?_
  obtain ⟨i,hi,e⟩ := (mem_filter.mp h).2
  obtain ⟨i',hi',e'⟩ := (mem_filter.mp g).2
  exact disjoint_left.mp dis hi ((Option.some.inj (e'.symm.trans e)) ▸ hi')

/-- The slice may fix any physical strings away from the active sites.
Only nontrivial transitions need an interval witness. -/
structure Swaps (f : Word J → Bool) (owner : J → Option I) (orig current : Word I → Word J)
    (U : Finset I) (L : Finset (Word I)) (M : Moves I) : Prop where
  keep : ∀ x y i, i ∈ U → x i = y i → ∀ j, owner j = some i → orig x j = current y j
  perm : ∀ R ⊆ U, Set.BijOn (M R) ↑L ↑L
  fresh : ∀ R ⊆ U, ∀ x ∈ L, ∀ j, current x j ≠ current (M R x) j → j ∈ bits owner R
  witness : ∀ R ⊆ U, ∀ x ∈ L, M R x ≠ x →
    ∃ z, Between (current x) z (current (M R x)) ∧
      f (current x) ≠ f z ∧ f z ≠ f (current (M R x))

variable {f : Word J → Bool} {orig current : Word I → Word J} {M : Moves I}
  {L : Finset (Word I)} {C : Set (Word I)} {x y : Word I} {a K : ℕ}

omit [Fintype I] in
lemma Swaps.trace (h : Swaps f owner orig current U L M) (hx : x ∈ L)
    (hist : Trace M x S y a) (hs : S ⊆ U) (T : Finset J) (hd : Disjoint T (bits owner S))
    (start : Reached f (orig '' C) T 0 (current x)) :
    y ∈ L ∧ Reached f (orig '' C) (T ∪ bits owner S) (2*a) (current y) := by
  induction hist with
  | start =>
    have e : bits owner ∅ = ∅ := by ext; simp [bits]
    simpa [e] using And.intro hx start
  | @next S y a prev R dis ih =>
    rw [bits_union] at hd ⊢
    obtain ⟨hl,hp⟩ := ih (subset_union_left.trans hs) (disjoint_union_right.mp hd).1
    have hr := subset_union_right.trans hs
    have d := disjoint_union_left.mpr ⟨(disjoint_union_right.mp hd).2,bits_disjoint owner dis⟩
    refine ⟨(h.perm R hr).mapsTo hl,?_⟩
    rw [← union_assoc]
    by_cases eq : M R y = y
    · have e := hp.extend d (h.fresh R hr y hl)
      simpa [eq,jump] using e
    · obtain ⟨z,mid,h1,h2⟩ := h.witness R hr y hl eq
      simpa [eq,Nat.mul_add] using hp.via d (h.fresh R hr y hl) mid h1 h2

lemma Swaps.budget (h : Swaps f owner orig current U L M)
    (low : ∀ z ∈ C, W f (orig z) ≤ K) : Budget M L U C (K/2) := by
  refine ⟨fun R hr _ hx => (h.perm R hr).mapsTo hx,?_⟩
  rintro x S y a hx hs hist ⟨z,hz,e⟩
  have seed : Reached f (orig '' C) ∅ 0 (orig z) := initial.mpr ⟨⟨z,hz,rfl⟩,rfl⟩
  have fresh : ∀ j, orig z j ≠ current x j → j ∈ (bits owner S)ᶜ := by
    intro j hj
    refine mem_compl.mpr fun g => ?_
    obtain ⟨i,hi,hij⟩ := (mem_filter.mp g).2
    exact hj (h.keep z x i (hs hi) (mem_filter.mp (e hi)).2.symm j hij)
  have prep := (seed.extend (by simp) fresh).down (Nat.zero_le _)
  rw [empty_union] at prep
  have path := (h.trace hx hist hs _ disjoint_compl_left prep).2
  have cap := path.bound (K := K) (by rintro _ ⟨w,hw,rfl⟩; exact low w hw)
  omega

/-- Swapping matched live pairs on a Bernoulli chunk moves only a small
fraction of live inputs. No rank or segment budget is assumed. -/
theorem Swaps.movement_le (h : Swaps f owner orig current U L M)
    (low : ∀ z ∈ C, W f (orig z) ≤ K) {c p : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hC : c ≤ density C) (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    toss U p (moved M L) ≤ 64*((K/2:ℕ)+1:ℝ)*price c*p*L.card :=
  movement (h.budget low) h.perm hc hC hp

end
end GeodesicConsensus
