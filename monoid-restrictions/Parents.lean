module

public import Chains
public import LocalPieces

@[expose] public section
namespace MonoidRestrictions.Physical
open Components Separators Finset
noncomputable section

variable {I M : Type} [Monoid M] {R : ℕ} {hit : I → ℕ → Prop}
  {l : List (Window I)} {w : Finset I → ℕ → M}

private theorem before (h : Layout R hit l) {xs ys : List (Window I)} {z : Window I}
    (eq : l = xs ++ z :: ys) (x) (hx : x ∈ xs ++ [z]) : x.hi < z.hi+1 := by
  rcases List.mem_append.mp hx with prev | last
  · have hs := h.sorted
    rw [eq] at hs
    have := (List.pairwise_append.mp hs).2.2 x prev z List.mem_cons_self
    have := h.bounds z (eq.symm ▸ List.mem_append_right _ List.mem_cons_self)
    omega
  · rw [List.mem_singleton.mp last]; omega

private theorem after (h : Layout R hit l) {xs ys : List (Window I)} {z : Window I}
    (eq : l = xs ++ z :: ys) (x) (hx : x ∈ z :: ys) : z.lo ≤ x.lo := by
  rcases List.mem_cons.mp hx with rfl | tail
  · exact le_rfl
  have hs := h.sorted
  rw [eq] at hs
  have := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 x tail
  have := h.bounds z (eq.symm ▸ List.mem_append_right _ List.mem_cons_self)
  omega

variable [DecidableEq I]

/-- The trailing fixed product may be singular. It is multiplied on the
right after comparing the chains; no cancellation is used. -/
private theorem suffix (h : Layout R hit l) (hw : Local R hit w)
    (z : Window I) (zs : List (Window I)) (xs : List (Window I)) (eq : l = xs ++ z :: zs) :
    ∃ v, ∀ B, piece w B (z.lo+1) R = eval B (chain w z zs) * v := by
  induction zs generalizing xs z with
  | nil =>
    have hz : z ∈ l := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨span, endz⟩ := h.bounds z hz
    refine ⟨piece w ∅ (z.hi+1) R,fun B => ?_⟩
    have gap := h.piece_gap hw (xs := xs ++ [z]) (ys := []) (by simpa using eq)
      endz le_rfl (before h eq) (by simp) B
    rw [cut w B span.le endz, gap, (h.flanks hw hz B).2, h.piece_inside hw hz B]
    simp [chain,eval,cross,enabled]
  | cons y ys ih =>
    have hz : z ∈ l := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨span, endz⟩ := h.bounds z hz
    have next : l = (xs ++ [z]) ++ y :: ys := by simpa using eq
    have hy : y ∈ l := next.symm ▸ List.mem_append_right _ List.mem_cons_self
    have yr : y.lo < R := by have := h.bounds y hy; omega
    have zy : z.hi < y.lo := by
      have hs := h.sorted
      rw [eq] at hs
      exact (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 y List.mem_cons_self
    obtain ⟨v,ev⟩ := ih y (xs ++ [z]) next
    refine ⟨v, fun B => ?_⟩
    have gap := h.piece_gap hw next zy yr.le (before h eq) (after h next) B
    rw [cut w B span.le endz, cut w B zy yr, gap, ev, (h.flanks hw hz B).2,
      (h.flanks hw hy B).1, h.piece_inside hw hz B]
    simp [chain,eval,cross,enabled,connect,mul_assoc]

variable [Fintype M] [DecidableEq M]

theorem parent (h : Layout R hit l) (hw : Local R hit w) (ht : Tests R hit w) :
    ∃ (a : M) (L : List (Step I M)), owners L = l.map Window.site ∧ Tested a L ∧
      ∀ B C, (∀ x ∈ im a, x * eval B L = x * eval C L) → piece w B 0 R = piece w C 0 R := by
  cases l with
  | nil =>
    have eq (B : Finset I) := h.piece_gap hw (xs := []) (ys := []) rfl (Nat.zero_le R)
      le_rfl (by simp) (by simp) B
    exact ⟨1,[],rfl,trivial,fun B C _ => (eq B).trans (eq C).symm⟩
  | cons z zs =>
    refine ⟨w ∅ z.lo,chain w z zs,chain_owners w z zs,
      chain_tested w h ht (fun _ hz => h.flanks hw hz) z zs (.refl _),?_⟩
    obtain ⟨v,ev⟩ := suffix h hw z zs [] rfl
    have hz : z ∈ z :: zs := List.mem_cons_self
    have zr : z.lo < R := by have := h.bounds z hz; omega
    have eq (B : Finset I) : piece w B 0 R =
        (piece w ∅ 0 z.lo * w ∅ z.lo) * eval B (chain w z zs) * v := by
      have gap := h.piece_gap hw (xs := []) (ys := z :: zs) rfl (Nat.zero_le _) zr.le
        (by simp) (after h (xs := []) (ys := zs) (z := z) rfl) B
      rw [cut w B (Nat.zero_le _) zr, gap, (h.flanks hw hz B).1, ev, mul_assoc _ (eval ..)]
    intro B C agree
    rw [eq B, eq C, agree _ (mem_image_of_mem (· * w ∅ z.lo) (mem_univ (piece w ∅ 0 z.lo)))]

open scoped Classical in
theorem measured {P : Type} [Fintype P] {n e t : ℕ} (law : ∀ x : M, x^(n+e) = x^n)
    (hit : P → I → ℕ → Prop) (w : P → Finset I → ℕ → M)
    (layouts : ∀ p, ∃ l, Layout R (hit p) l) (hw : ∀ p, Local R (hit p) (w p))
    (ht : ∀ p, Tests R (hit p) (w p))
    (light : ∀ i, (univ.filter fun p => ∃ j, hit p i j).card ≤ t) (S : Finset I) :
    ∃ (T : Finset I) (Q : Finset (ℕ × Finset I)), T ⊆ S ∧
      S.card ≤ Fintype.card P * Fintype.card M + Fintype.card M ^ t * T.card ∧
      Q.card ≤ Fintype.card P * Fintype.card M ∧
      (∀ q ∈ Q, 0 < q.1 ∧ q.1 ∣ e ∧ q.2 ⊆ T) ∧
      ∀ B ⊆ T, ∀ C ⊆ T, (∀ q ∈ Q, reading q B = reading q C) →
        ∀ p, piece (w p) B 0 R = piece (w p) C 0 R := by
  choose l hl using layouts
  choose a L own test dec using fun p => parent (hl p) (hw p) (ht p)
  have distinct (p) : (owners (L p)).Nodup := by rw [own]; exact (hl p).distinct
  have cost (i) : (univ.filter fun p => i ∈ owners (L p)).card ≤ t := by
    refine le_trans (card_le_card ?_) (light i)
    intro p hp
    rw [mem_filter, own] at hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp.2
    exact mem_filter.mpr ⟨mem_univ _,_,((hl p).ends z hz).1⟩
  obtain ⟨T,Q,sub,size,num,ord,agree⟩ := measurements law a L test distinct cost S
  exact ⟨T,Q,sub,size,num,ord,fun B hb C hc eq p => dec p B C (agree B hb C hc eq p)⟩

#print axioms parent
#print axioms measured
end
end MonoidRestrictions.Physical
