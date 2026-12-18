module
public import Packets
public import Balance
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section
namespace CutSeparators

def Aff.dot (v u : Aff) := v.a*u.a + v.b*u.b + v.c*u.c
private def chart (t : ℝ) (v : Aff) : Aff := ⟨v.a,v.b,v.c*t⟩
private theorem chart_add (t : ℝ) (v w : Aff) : chart t (v+w) = chart t v + chart t w := by
  change Aff.mk (v.a+w.a) (v.b+w.b) ((v.c+w.c)*t) = Aff.mk (v.a+w.a) (v.b+w.b) (v.c*t+w.c*t)
  rw [add_mul]

namespace Expr

/-- Vertices of a finitely generated polytope, in the strict supporting
    functional characterization. Equal generating points count only once. -/
def Vertex (e : Expr) (v : Aff) : Prop :=
  e.Gen v ∧ ∃ u, ∀ w, e.Gen w → w ≠ v → v.dot u < w.dot u

private def sectionAt (t : ℝ) : Expr → Expr
  | leaf a => leaf (chart t a)
  | plus l r => plus (sectionAt t l) (sectionAt t r)
  | min l r => min (sectionAt t l) (sectionAt t r)

private theorem shape (e : Expr) (t : ℝ) : (sectionAt t e).depth = e.depth ∧
    (sectionAt t e).count = e.count := by
  induction e <;> simp_all [sectionAt, depth, count]

private theorem optimal (e : Expr) (t : ℝ) (p : Point) : ∃ v, e.Gen v ∧
    (sectionAt t e).pick p = chart t v ∧
    ∀ w, e.Gen w → (chart t v).eval p ≤ (chart t w).eval p := by
  induction e with
  | leaf a => exact ⟨a,rfl,rfl,fun w hw => by rw [Gen] at hw; rw [hw]⟩
  | plus l r il ir =>
    obtain ⟨a,ha,fa,oa⟩ := il
    obtain ⟨b,hb,fb,ob⟩ := ir
    refine ⟨a+b,⟨a,b,ha,hb,rfl⟩, by rw [sectionAt,pick,fa,fb,chart_add],?_⟩
    rintro _ ⟨x,y,hx,hy,rfl⟩
    rw [chart_add,chart_add,Aff.eval_add,Aff.eval_add]
    exact add_le_add (oa x hx) (ob y hy)
  | min l r il ir =>
    obtain ⟨a,ha,fa,oa⟩ := il
    obtain ⟨b,hb,fb,ob⟩ := ir
    by_cases h : (chart t a).eval p ≤ (chart t b).eval p
    · exact ⟨a,Or.inl ha, by rw [sectionAt,pick,fa,fb,ite_eq_left h],
        fun w hw => Or.elim hw (oa w) (fun ho => h.trans (ob w ho))⟩
    · exact ⟨b,Or.inr hb, by rw [sectionAt,pick,fa,fb,ite_eq_right h],
        fun w hw => Or.elim hw (fun ho => (le_of_not_ge h).trans (oa w ho)) (ob w)⟩

private def level (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1 else -1

private theorem normalize (u : Aff) : ∃ i : Fin 3, ∃ p : Point, ∀ v w : Aff,
    v.dot u < w.dot u → (chart (level i) v).eval p < (chart (level i) w).eval p := by
  rcases lt_trichotomy u.c 0 with h | h | h
  · refine ⟨2, (u.a/(-u.c),u.b/(-u.c)), fun v w hv => ?_⟩
    have eq (a : Aff) : (-u.c)*(chart (level 2) a).eval (u.a/(-u.c),u.b/(-u.c)) = a.dot u := by
      simp [Aff.eval,chart,level,Aff.dot]
      field_simp [h.ne]
      ring
    apply lt_of_mul_lt_mul_left _ (neg_pos.mpr h).le
    rwa [eq,eq]
  · exact ⟨0, (u.a,u.b),fun v w hv => by simpa [Aff.dot,Aff.eval,chart,level,h] using hv⟩
  · refine ⟨1, (u.a/u.c,u.b/u.c), fun v w hv => ?_⟩
    apply lt_of_mul_lt_mul_left _ h.le
    simp [Aff.eval,chart,level]
    unfold Aff.dot at hv
    field_simp
    linarith

private theorem witness (e : Expr) {v : Aff} (hv : e.Vertex v) :
    ∃ i : Fin 3, ∃ p : Point, ∀ w, e.Gen w → w ≠ v →
      (chart (level i) v).eval p < (chart (level i) w).eval p := by
  obtain ⟨_,u,hu⟩ := hv
  obtain ⟨i,p,h⟩ := normalize u
  exact ⟨i,p,fun w hw hn => h v w (hu w hw hn)⟩

/-- Three charts suffice, including the directions with last coordinate
    exactly zero. No perturbation or general position is needed. -/
theorem vertex_bound {I : Type} [Fintype I] (e : Expr) (v : I → Aff)
    (inj : Function.Injective v) (hv : ∀ i, e.Vertex (v i)) :
    Fintype.card I ≤ 3 * (e.size^16 + 1)^32 := by
  classical
  obtain ⟨r,sz,hg⟩ := balance_count e
  choose s p hp using fun i => witness e (hv i)
  have sel (i : I) : (sectionAt (level (s i)) r).pick (p i) = chart (level (s i)) (v i) := by
    obtain ⟨w,hw,eq,mn⟩ := optimal r (level (s i)) (p i)
    have he : w = v i := by
      by_contra hn
      exact (hp i w ((hg w).mpr hw) hn).not_ge (mn (v i) ((hg _).mp (hv i).1))
    rwa [he] at eq
  have fiber (j : Fin 3) : Fintype.card {i : I // s i = j} ≤ (e.size^16 + 1)^32 := by
    have hi : Function.Injective (fun i : {i : I // s i = j} => (sectionAt (level j) r).pick (p i.val)) := by
      intro a b h
      have sa := sel a.val
      have sb := sel b.val
      rw [a.property] at sa
      rw [b.property] at sb
      change (sectionAt (level j) r).pick (p a.val) = (sectionAt (level j) r).pick (p b.val) at h
      rw [sa,sb] at h
      apply Subtype.ext
      apply inj
      by_contra hn
      have ht := hp a.val (v b.val) (hv b.val).1 (Ne.symm hn)
      rw [a.property,h] at ht
      exact (lt_irrefl _) ht
    have k := pick_bound (sectionAt (level j) r) (fun i : {i : I // s i = j} => p i.val) hi
    rw [(shape _ _).1,(shape _ _).2] at k
    exact k.trans (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) 32)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv s), Fintype.card_sigma]
  exact (Finset.sum_le_sum (fun j _ => fiber j)).trans (by simp)

#print axioms vertex_bound
end Expr
end CutSeparators
