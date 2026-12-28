module

public import Basic

@[expose] public section

namespace LeakyCovers.Promise
open Finset
open scoped Classical
noncomputable section

variable {I Ω : Type} [DecidableEq I]

/-- The header is a label on raw inputs, not an extra observable coordinate. -/
def Rich (Y : Bool → Ω → Input I) (k : ℕ) : Prop :=
  ∀ (s : Finset I), s.card ≤ k → ∀ (z : Input I) (b : Bool), ∃ u, Agrees z (Y b u) s

def Exact (Y : Bool → Ω → Input I) (tree : Tree I Bool) : Prop :=
  ∀ b u, tree.run (Y b u) = b

def asked : Tree I Bool → Input I → Finset I
  | .leaf _, _ => ∅
  | .query i yes no, x => insert i (if x i then asked yes x else asked no x)

private theorem path (tree : Tree I Bool) (x y : Input I) (h : Agrees x y (asked tree x)) :
    tree.run y = tree.run x := by
  induction tree with
  | leaf => rfl
  | query i yes no hy hn =>
    rw [asked] at h
    have eq := h i (mem_insert_self _ _)
    have sub := fun j hj => h j (mem_insert_of_mem hj)
    rw [Tree.run,Tree.run,eq]
    split <;> rename_i e
    · rw [ite_eq_left e] at sub; exact hy sub
    · rw [ite_eq_right e] at sub; exact hn sub

/-- Each leaf occurrence contributes one iff reached by a promised input. -/
def reached : Tree I Bool → Set (Input I) → ℕ
  | .leaf _, X => if X.Nonempty then 1 else 0
  | .query i yes no, X =>
    reached yes {x ∈ X | x i = true} + reached no {x ∈ X | x i = false}

omit [DecidableEq I] in
private theorem one (tree : Tree I Bool) {X : Set (Input I)} {x} (hx : x ∈ X) :
    1 ≤ reached tree X := by
  induction tree generalizing X with
  | leaf => simp [reached,show X.Nonempty from ⟨x,hx⟩]
  | query i yes no hy hn =>
    rw [reached]
    cases e : x i
    · exact (hn (X := {y ∈ X | y i = false}) ⟨hx,e⟩).trans (Nat.le_add_left _ _)
    · exact (hy (X := {y ∈ X | y i = true}) ⟨hx,e⟩).trans (Nat.le_add_right _ _)

variable {Y : Bool → Ω → Input I} {k : ℕ}

private theorem branches (rich : Rich Y k) (tree : Tree I Bool) (s : Finset I) (z : Input I)
    (X : Set (Input I)) (small : s.card ≤ k)
    (live : ∀ b u, Agrees z (Y b u) s → Y b u ∈ X)
    (ok : ∀ b u, Agrees z (Y b u) s → tree.run (Y b u) = b) :
    2^(k + 1 - s.card) ≤ reached tree X := by
  induction tree generalizing s z X with
  | leaf d =>
    obtain ⟨u,hu⟩ := rich s small z (!d)
    have bad : d = !d := ok _ u hu
    cases d <;> contradiction
  | query i yes no hy hn =>
    rw [reached]
    by_cases hi : i ∈ s
    · cases e : z i
      · apply le_trans _ (Nat.le_add_left _ _)
        apply hn s z _ small
        · exact fun b u h => ⟨live b u h,(h i hi).trans e⟩
        · intro b u h; simpa [Tree.run,h i hi,e] using ok b u h
      · apply le_trans _ (Nat.le_add_right _ _)
        apply hy s z _ small
        · exact fun b u h => ⟨live b u h,(h i hi).trans e⟩
        · intro b u h; simpa [Tree.run,h i hi,e] using ok b u h
    have ext (v b : Bool) (u : Ω) (h : Agrees (Function.update z i v) (Y b u) (insert i s)) :
        Agrees z (Y b u) s ∧ Y b u i = v := by
      refine ⟨fun j hj => ?_,by simpa using h i (mem_insert_self _ _)⟩
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      simpa [ne] using h j (mem_insert_of_mem hj)
    by_cases full : s.card = k
    · rw [full, Nat.add_sub_cancel_left,pow_one]
      obtain ⟨u,a⟩ := rich s small z true
      obtain ⟨v,b⟩ := rich s small z false
      have two (t : Tree I Bool) (U : Set (Input I)) (x y : Input I) (hx : x ∈ U) (hy' : y ∈ U)
          (diff : t.run x ≠ t.run y) : 2 ≤ reached t U := by
        induction t generalizing U with
        | leaf => exact False.elim (diff rfl)
        | query j l r il ir =>
          rw [reached]
          cases ex : x j <;> cases ey : y j <;> simp only [Tree.run,ex,ey,Bool.false_eq_true,↓reduceIte] at diff
          · exact (ir {w ∈ U | w j = false} ⟨hx,ex⟩ ⟨hy',ey⟩ diff).trans (Nat.le_add_left _ _)
          · exact Nat.add_le_add (one l (X := {w ∈ U | w j = true}) (x := y) ⟨hy',ey⟩)
              (one r (X := {w ∈ U | w j = false}) (x := x) ⟨hx,ex⟩)
          · exact Nat.add_le_add (one l (X := {w ∈ U | w j = true}) (x := x) ⟨hx,ex⟩)
              (one r (X := {w ∈ U | w j = false}) (x := y) ⟨hy',ey⟩)
          · exact (il {w ∈ U | w j = true} ⟨hx,ex⟩ ⟨hy',ey⟩ diff).trans (Nat.le_add_right _ _)
      exact two (.query i yes no) X _ _ (live _ _ a) (live _ _ b) (by rw [ok _ _ a,ok _ _ b]; decide)
    have step : (insert i s).card ≤ k := by rw [card_insert_of_notMem hi]; omega
    rw [show k+1-s.card = k+1-(insert i s).card+1 by rw [card_insert_of_notMem hi]; omega,
      pow_succ,Nat.mul_two]
    apply Nat.add_le_add
    · apply hy _ (Function.update z i true) _ step
      · exact fun b u h => ⟨live _ _ (ext _ _ _ h).1,(ext _ _ _ h).2⟩
      · intro b u h; simpa [Tree.run,(ext _ _ _ h).2] using ok _ _ (ext _ _ _ h).1
    · apply hn _ (Function.update z i false) _ step
      · exact fun b u h => ⟨live _ _ (ext _ _ _ h).1,(ext _ _ _ h).2⟩
      · intro b u h; simpa [Tree.run,(ext _ _ _ h).2] using ok _ _ (ext _ _ _ h).1

theorem lower (rich : Rich Y k) (tree : Tree I Bool) (ok : Exact Y tree) :
    (∀ b u, k < (asked tree (Y b u)).card) ∧
    2^(k+1) ≤ reached tree {x | ∃ b u, Y b u = x} := by
  constructor
  · intro b u
    by_contra! small
    obtain ⟨v,hv⟩ := rich _ small (Y b u) (!b)
    have eq := path tree _ _ hv
    rw [ok _ _,ok _ _] at eq
    cases b <;> contradiction
  · simpa using branches rich tree ∅ (fun _ => false) {x | ∃ b u, Y b u = x} (by simp)
      (fun b u _ => ⟨b,u,rfl⟩) (fun b u _ => ok b u)

variable [Fintype I]

def literal (p : I × Bool) : Term I Bool := ⟨{p.1},fun _ => p.2,p.2⟩

private theorem tally (x : Input I) (b : Bool) (w : ℝ) :
    (∑ _ ∈ hits literal x b, w) = ((univ.filter fun i => x i = b).card : ℝ) * w := by
  have eq : hits literal x b = (univ.filter fun i => x i = b).image (fun i => (i,b)) := by
    ext ⟨i,v⟩
    cases v <;> cases b <;> simp [literal,Term.Hit,Agrees]
  rw [eq, sum_const,card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1),nsmul_eq_mul]

/-- Unit correct mass, leakage at most one third, with no assertion off the image. -/
theorem votes (Y : Bool → Ω → Input I) (pos : 0 < Fintype.card I)
    (err : ∀ b u, 4 * (univ.filter fun i => Y b u i ≠ b).card ≤ Fintype.card I) :
    ∃ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) ∧ (∑ p, w p) = 8/3 ∧
      ∀ b u, 1 ≤ ∑ p ∈ hits literal (Y b u) b, w p ∧
        ∀ d, d ≠ b → ∑ p ∈ hits literal (Y b u) d, w p ≤ 1/3 := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast pos
  refine ⟨fun _ => 4/(3*(Fintype.card I : ℝ)),fun _ => by positivity,?_,?_⟩
  · rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  intro b u
  have bad := err b u
  have part := card_filter_add_card_filter_not (s := univ) (fun i => Y b u i = b)
  rw [card_univ] at part
  change (univ.filter fun i => Y b u i = b).card + (univ.filter fun i => Y b u i ≠ b).card = _ at part
  constructor
  · rw [tally,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 3 * Fintype.card I ≤ (univ.filter fun i => Y b u i = b).card * 4 by omega)
  · intro d ne
    have eq : (univ.filter fun i => Y b u i = d) = (univ.filter fun i => Y b u i ≠ b) := by
      ext i
      simp only [mem_filter]
      generalize Y b u i = v
      cases d <;> cases b <;> cases v <;> first | contradiction | simp
    rw [tally,eq,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show (univ.filter fun i => Y b u i ≠ b).card * 4 * 3 ≤ 3 * Fintype.card I by omega)

end
end LeakyCovers.Promise
