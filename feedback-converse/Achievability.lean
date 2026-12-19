module

public import FeedbackConverse
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Constant-weight block codes with feedback and a final received-weight code. -/
@[expose] public section
namespace Feedback
open Finset
open scoped Classical
noncomputable section
variable {X : Type} {S : Finset X} {h e b p : ℕ}

/-- Concatenate a prefix code with a code chosen by its received prefix. -/
def splice (b : ℕ) (f : Strategy) (g : Word → Strategy) : Strategy := fun w =>
  if w.length < b then f w else g (w.drop (w.length-b)) (w.take (w.length-b))

private theorem splice_prefix (f : Strategy) (g : Word → Strategy) (w : Word)
    (hw : w.length ≤ b) : legal (splice b f g) w = legal f w ∧
      misses (splice b f g) w = misses f w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons y w ih =>
    have l : w.length < b := hw
    obtain ⟨a,c⟩ := ih l.le
    simp only [legal,misses,a,c,show splice b f g w = f w from ite_eq_left l,and_self]

private theorem splice_after (f : Strategy) (g : Word → Strategy) (w : Word)
    (hw : w.length = b) : after (splice b f g) w = g w := by
  funext v
  simp [after,splice,hw]

def seen : Word → Finset ℕ
  | [] => ∅
  | y :: w => if y then insert w.length (seen w) else seen w

private theorem seen_sub (w : Word) : seen w ⊆ range w.length := by
  induction w with
  | nil => simp [seen]
  | cons y w ih =>
    rw [seen,List.length_cons,range_add_one]
    split
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

private theorem fresh (w : Word) : w.length ∉ seen w := fun h =>
  (Nat.lt_irrefl _) (mem_range.mp (seen_sub w h))

private def finish (k : ℕ) : Strategy := fun w => decide ((seen w).card < k)

private theorem finish_count (k : ℕ) (w : Word) (ok : legal (finish k) w) :
    (seen w).card ≤ k ∧ ((seen w).card = k ∨ (seen w).card + misses (finish k) w = w.length) := by
  induction w with
  | nil => simp [seen,misses]
  | cons y w ih =>
    rw [legal,Bool.and_eq_true] at ok
    have h := ih ok.1
    have a := ok.2
    cases y <;> by_cases l : (seen w).card < k <;>
      simp [finish,seen,misses,l,card_insert_of_notMem (fresh w)] at a h ⊢ <;> omega

/-- One of `h-e` different weights can always be delivered. -/
private theorem final_code (size : S.card ≤ h-e) : ∃ F, Decodes S F h e 1 := by
  let id (x : X) := if hx : x ∈ S then (Fintype.equivFin S ⟨x,hx⟩).val else 0
  have decode (w : Word) (hw : w.length = h) (x) (hx : x ∈ S)
      (ok : legal (finish (id x)) w) (few : misses (finish (id x)) w ≤ e) : (seen w).card = id x := by
    have l : id x < S.card := by
      simp only [id,hx,dite_true,← Fintype.card_coe S]
      exact Fin.isLt _
    obtain ⟨up,eq|eq⟩ := finish_count (id x) w ok
    · exact eq
    · omega
  refine ⟨fun x => finish (id x),fun w hw => card_le_one.mpr ?_⟩
  intro x hx y hy
  obtain ⟨ax,bx,cx⟩ := mem_filter.mp hx
  obtain ⟨ay,by',cy⟩ := mem_filter.mp hy
  have eq := (decode w hw x ax bx cx).symm.trans (decode w hw y ay by' cy)
  simp only [id,ax,ay,dite_true] at eq
  exact congrArg Subtype.val ((Fintype.equivFin S).injective (Fin.ext eq))

private def send (a : Finset ℕ) : Strategy := fun w => decide (w.length ∈ a)

private theorem sent (a : Finset ℕ) (w : Word) (ok : legal (send a) w) :
    seen w ⊆ a ∧ (seen w).card + misses (send a) w = (a ∩ range w.length).card := by
  induction w with
  | nil => simp [seen,misses]
  | cons y w ih =>
    rw [legal,Bool.and_eq_true] at ok
    obtain ⟨sub,eq⟩ := ih ok.1
    have cond := ok.2
    have ne : w.length ∉ a ∩ range w.length := by simp
    rw [List.length_cons,range_add_one]
    by_cases ha : w.length ∈ a
    · have e : a ∩ insert w.length (range w.length) = insert w.length (a ∩ range w.length) := by
        ext; simp; grind
      rw [e,card_insert_of_notMem ne]
      cases y
      · refine ⟨sub,?_⟩
        rw [misses]
        simp [seen,send,ha] at eq ⊢
        omega
      · refine ⟨insert_subset ha sub,?_⟩
        rw [misses,seen,ite_eq_left rfl,card_insert_of_notMem (fresh w)]
        simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]; omega
    · have e : a ∩ insert w.length (range w.length) = a ∩ range w.length := by
        ext; simp; grind
      rw [e]
      cases y
      · refine ⟨sub,?_⟩; simpa [misses,seen,send,ha] using eq
      · simp [send,ha] at cond

/-- Balance the addresses by embedding the messages into a rectangle. -/
private theorem assign (S : Finset X) (hp : p ≤ b) :
    ∃ a : X → Finset ℕ, (∀ x ∈ S, a x ⊆ range b ∧ (a x).card = p) ∧
      ∀ R : Finset ℕ, R ⊆ range b → R.card ≤ p →
        (S.filter fun x => R ⊆ a x).card ≤
          (b - R.card).choose (p - R.card) * (S.card / b.choose p + 1) := by
  let A := (range b).powersetCard p
  let g := S.card / b.choose p + 1
  have pos := Nat.choose_pos hp
  have room : Fintype.card S ≤ Fintype.card (↥A × Fin g) := by
    simp only [A,g,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,card_powersetCard,
      card_range,Nat.mul_add,mul_one]
    rw [Nat.mul_comm (b.choose p)]
    exact (Nat.lt_div_mul_add pos).le
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le room
  let a (x : X) := if hx : x ∈ S then (code ⟨x,hx⟩).1.val else ∅
  have valid (x) (hx : x ∈ S) : a x ⊆ range b ∧ (a x).card = p := by
    rw [show a x = _ from dite_eq_left hx]
    exact mem_powersetCard.mp (code ⟨x,hx⟩).1.property
  refine ⟨a,valid,fun R hr small => ?_⟩
  let T := S.filter fun x => R ⊆ a x
  let U := (range b \ R).powersetCard (p-R.card)
  have mem (x : T) := mem_filter.mp x.property
  let f (x : T) : ↥U × Fin g :=
    (⟨a x.val \ R,mem_powersetCard.mpr ⟨sdiff_subset_sdiff (valid _ (mem x).1).1 (Subset.refl _),
      by rw [card_sdiff_of_subset (mem x).2,(valid _ (mem x).1).2]⟩⟩,(code ⟨x.val,(mem x).1⟩).2)
  have inj : Function.Injective f := by
    intro x y e
    have eq : a x.val \ R = a y.val \ R := congrArg (fun v : ↥U × Fin g => v.1.val) e
    have full := congrArg (fun z => z ∪ R) eq
    simp only [sdiff_union_of_subset (mem x).2,sdiff_union_of_subset (mem y).2] at full
    simp only [a,(mem x).1,(mem y).1,dite_true] at full
    exact Subtype.ext (congrArg (fun x : S => x.val) (code.injective
      (Prod.ext (Subtype.ext full) (congrArg (fun v : ↥U × Fin g => v.2) e))))
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin] at c
  unfold U at c
  rw [card_powersetCard,card_sdiff_of_subset hr,card_range] at c
  exact c

/-- Every compatible message costs the same number of errors on a
constant-weight prefix. Only those messages need a continuation. -/
private theorem extend_code (bh : b ≤ h) (a : X → Finset ℕ)
    (valid : ∀ x ∈ S, a x ⊆ range b ∧ (a x).card = p)
    (next : ∀ w : Word, w.length = b → (seen w).card ≤ p → p - (seen w).card ≤ e →
      ∃ G, Decodes (S.filter fun x => seen w ⊆ a x) G (h-b) (e-(p-(seen w).card)) 1) :
    ∃ F, Decodes S F h e 1 := by
  have all (w : Word) : ∃ G, w.length = b → (seen w).card ≤ p → p - (seen w).card ≤ e →
      Decodes (S.filter fun x => seen w ⊆ a x) G (h-b) (e-(p-(seen w).card)) 1 := by
    by_cases ok : w.length = b ∧ (seen w).card ≤ p ∧ p - (seen w).card ≤ e
    · obtain ⟨G,hG⟩ := next w ok.1 ok.2.1 ok.2.2
      exact ⟨G,fun _ _ _ => hG⟩
    · exact ⟨fun _ _ => false,fun l r s => (ok ⟨l,r,s⟩).elim⟩
  choose G hg using all
  let F (x : X) := splice b (send (a x)) (fun w => G w x)
  refine ⟨F,fun z hz => ?_⟩
  let w := z.drop (h-b)
  let v := z.take (h-b)
  have hw : w.length = b := by simp [w,hz]; omega
  have hv : v.length = h-b := by simp [v,hz]
  have eq : v ++ w = z := List.take_append_drop ..
  have sub : (S.filter fun x => legal (F x) z = true ∧ misses (F x) z ≤ e) ⊆
      (S.filter fun x => seen w ⊆ a x).filter fun x =>
        legal (G w x) v = true ∧ misses (G w x) v ≤ e-(p-(seen w).card) := by
    intro x hx
    obtain ⟨xs,ok,small⟩ := mem_filter.mp hx
    obtain ⟨l,c⟩ := splice_prefix (send (a x)) (fun w => G w x) w hw.le
    have afterEq : after (F x) w = G w x := splice_after _ _ _ hw
    rw [← eq,legal_append,afterEq,Bool.and_eq_true] at ok
    rw [← eq,misses_append,afterEq] at small
    obtain ⟨hs,count⟩ := sent (a x) w (l ▸ ok.1)
    rw [hw,inter_eq_left.mpr (valid x xs).1,(valid x xs).2] at count
    change misses (F x) w = _ at c
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨xs,hs⟩,ok.2,by omega⟩
  by_cases good : (seen w).card ≤ p ∧ p - (seen w).card ≤ e
  · exact (card_le_card sub).trans (hg w hw good.1 good.2 v hv)
  apply card_le_one.mpr
  intro x hx
  obtain ⟨xs,ok,small⟩ := mem_filter.mp hx
  obtain ⟨l,c⟩ := splice_prefix (send (a x)) (fun w => G w x) w hw.le
  rw [← eq,legal_append,Bool.and_eq_true] at ok
  rw [← eq,misses_append] at small
  obtain ⟨_,count⟩ := sent (a x) w (l ▸ ok.1)
  rw [hw,inter_eq_left.mpr (valid x xs).1,(valid x xs).2] at count
  change misses (F x) w = _ at c
  exact (good (by omega)).elim

variable {a : ℝ}

private theorem mode (a : ℝ) (b : ℕ) : ∃ p ≤ b,
    (2-a)^b ≤ ((b:ℝ)+1) * ((1-a)^(b-p) * b.choose p) := by
  let f (p : ℕ) := (1-a)^(b-p) * b.choose p
  obtain ⟨p,hp,best⟩ := (range (b+1)).exists_max_image f (by simp)
  refine ⟨p,Nat.le_of_lt_succ (mem_range.mp hp),?_⟩
  rw [show 2-a = 1+(1-a) by ring,add_pow]
  simpa [f,nsmul_eq_mul] using sum_le_card_nsmul _ f _ best

private theorem survivors_price {r : ℕ} (ha : 0 ≤ a) (hi : a ≤ 1) (hr : r ≤ p) (hp : p ≤ b)
    (good : (2-a)^b ≤ ((b:ℝ)+1) * ((1-a)^(b-p) * b.choose p))
    (large : 2^b < S.card) {T : Finset X}
    (count : T.card ≤ (b-r).choose (p-r) * (S.card / b.choose p + 1)) :
    (T.card:ℝ) * (2-a)^b * a^(p-r) ≤ 2*((b:ℝ)+1)*S.card := by
  let g := S.card / b.choose p + 1
  have cover : (g:ℝ) * b.choose p ≤ 2 * S.card := by
    have le : g * b.choose p ≤ 2 * S.card := by
      unfold g; rw [Nat.add_mul,one_mul,Nat.mul_comm (S.card / _)]
      have := Nat.choose_le_two_pow b p
      have := Nat.mul_div_le S.card (b.choose p)
      omega
    exact_mod_cast le
  have nn := sub_nonneg.mpr hi
  have bin : a^(p-r) * (1-a)^(b-p) * (b-r).choose (p-r) ≤ 1 := by
    have one : (a + (1-a))^(b-r) = 1 := by rw [add_sub_cancel,one_pow]
    apply le_trans _ one.le
    rw [add_pow]
    have z := single_le_sum (s := range (b-r+1))
      (f := fun i => a^i*(1-a)^(b-r-i)*(b-r).choose i) (fun _ _ => by positivity)
      (mem_range.mpr (show p-r < b-r+1 by omega))
    rwa [show b-r-(p-r) = b-p by omega] at z
  have cap : (T.card:ℝ) ≤ ((b-r).choose (p-r):ℝ) * g := by exact_mod_cast count
  calc
    _ ≤ (((b-r).choose (p-r):ℝ) * g) *
        (((b:ℝ)+1)*((1-a)^(b-p)*b.choose p))*a^(p-r) := by
      have : 0 ≤ 2-a := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul cap good (by positivity) (by positivity))
        (by positivity)
    _ = (a^(p-r)*(1-a)^(b-p)*(b-r).choose (p-r)) * ((g:ℝ)*b.choose p) * ((b:ℝ)+1) := by ring
    _ ≤ 1 * (2*(S.card:ℝ)) * ((b:ℝ)+1) := mul_le_mul_of_nonneg_right
      (mul_le_mul bin cover (by positivity) zero_le_one) (by positivity)
    _ = _ := by ring

/-- Finite achievability at every length. The overhead `2^b+b` is independent
of the length. No choice of a subsequence or external coding theorem is needed. -/
theorem achieve (hb : 0 < b) (ha : 0 < a) (hi : a ≤ 1)
    (small : (S.card:ℝ) * (2-a)^(2^b+b) * (2*((b:ℝ)+1))^(h/b) ≤ (2-a)^h * a^e) :
    ∃ F, Decodes S F h e 1 := by
  let d := 2-a
  let K := 2*((b:ℝ)+1)
  have d1 : 1 ≤ d := by unfold d; linarith
  have dp : 0 < d := by linarith
  have K1 : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) b]
  have Kp : 0 < K := by linarith
  have charge : d*a ≤ 1 := by unfold d; nlinarith [sq_nonneg (1-a)]
  change (S.card:ℝ)*d^(2^b+b)*K^(h/b) ≤ d^h*a^e at small
  induction h using Nat.strong_induction_on generalizing S e with
  | ind h ih =>
    by_cases one : S.card ≤ 1
    · exact ⟨fun _ _ => false,fun _ _ => (card_filter_le _ _).trans one⟩
    have room : e + (2^b+b) < h := by
      by_contra! le
      have upper : d^h * a^e ≤ d^(2^b+b) := calc
        _ ≤ d^(e+(2^b+b))*a^e := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ d1 le) (by positivity)
        _ = d^(2^b+b)*(d*a)^e := by rw [pow_add,mul_pow]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by positivity) charge)
      have invalid : (S.card:ℝ) ≤ 1 := by
        apply le_of_mul_le_mul_right _ (show 0 < d^(2^b+b) by positivity)
        rw [one_mul]
        exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ K1)).trans (small.trans upper)
      exact one (by exact_mod_cast invalid)
    by_cases few : S.card ≤ 2^b
    · exact final_code (by omega)
    obtain ⟨p,hp,best⟩ := mode a b
    obtain ⟨addr,valid,cnt⟩ := assign S hp
    have bh : b ≤ h := ((Nat.le_add_left b (2^b)).trans (Nat.le_add_left _ e)).trans room.le
    refine extend_code bh addr valid ?_
    intro w hw hr he
    let T := S.filter fun x => seen w ⊆ addr x
    let j := p - (seen w).card
    have c := cnt (seen w) (by rw [← hw]; exact seen_sub _) hr
    have scale : (T.card:ℝ)*d^b*a^j ≤ K*S.card :=
      survivors_price ha.le hi hr hp best (not_le.mp few) c
    have div : h/b = (h-b)/b+1 := by
      rw [← Nat.add_div_right (h-b) hb,Nat.sub_add_cancel bh]
    apply ih (h-b) (Nat.sub_lt (hb.trans_le bh) hb)
    change (T.card:ℝ)*d^(2^b+b)*K^((h-b)/b) ≤ d^(h-b)*a^(e-j)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < d^b*a^j)
    calc
      _ = ((T.card:ℝ)*d^b*a^j)*(d^(2^b+b)*K^((h-b)/b)) := by ring
      _ ≤ (K*S.card)*(d^(2^b+b)*K^((h-b)/b)) :=
        mul_le_mul_of_nonneg_right scale (by positivity)
      _ = (S.card:ℝ)*d^(2^b+b)*K^(h/b) := by rw [div,pow_succ]; ring
      _ ≤ d^h*a^e := small
      _ = _ := by
        rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel bh,
          Nat.sub_add_cancel (show j ≤ e from he)]

#print axioms achieve

end
end Feedback
