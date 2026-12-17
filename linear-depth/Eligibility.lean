module
public import LinearDepth

/-! Finite memory for the subset constraints. Instead of storing the entire
history of games, a state stores the family of forbidden future unions. -/
@[expose] public section
noncomputable section
namespace JointProbes.Linear
open Separate Finset
open scoped Classical
variable {X Y K : Type} {R s t T i : ℕ} {δ : ℝ} {P : Protocol X Y K R s t}

structure World (P : Protocol X Y K R s t) where
  core : Stage P
  ban : Finset (Finset X)

namespace World
variable (w : World P)

def allows (S : Finset X) := ∀ B ⊆ S, B.Nonempty → B ∉ w.ban

theorem empty : w.allows ∅ := fun B h b => by
  obtain ⟨x,hx⟩ := b; exact False.elim (notMem_empty _ (h hx))

theorem down {S B : Finset X} (h : w.allows S) (e : B ⊆ S) : w.allows B :=
  fun _ a => h _ (a.trans e)

def rate (δ : ℝ) (B : Finset X) := if B ∈ w.ban then 0 else δ^B.card

variable [Fintype K] [Nonempty K]

def constraints (v : w.core.V) := (w.core.D v).powerset.erase ∅

theorem constrain {B : Finset X} (ne : B.Nonempty) (v : w.core.V) :
    B ∈ w.constraints v ↔ B ⊆ w.core.D v := by simp [constraints,ne.ne_empty]

variable [Fintype X] [Fintype Y]

instance : Fintype (World P) := Fintype.ofInjective (fun w => (w.core,w.ban)) (by
  rintro ⟨_,_⟩ ⟨_,_⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl,rfl⟩ := e; rfl)

theorem existsLaw (pos : 0 < δ) : ∃ p, Saddle p w.constraints (w.rate δ) w.core.score := by
  apply constrained _ _ _ w.core.initial _ _ w.core.pair
  · intro x; unfold rate; split <;> [exact le_rfl; positivity]
  · simp [constraints,w.core.D_empty]

def law (pos : 0 < δ) := (w.existsLaw pos).choose

theorem opt (pos : 0 < δ) : Saddle (w.law pos) w.constraints (w.rate δ) w.core.score :=
  (w.existsLaw pos).choose_spec

theorem limited (pos : 0 < δ) {B : Finset X} (ne : B.Nonempty) :
    prob (w.law pos) (fun v => B ⊆ w.core.D v) ≤ w.rate δ B := by
  simpa only [prob,w.constrain ne] using (w.opt pos).1 B

theorem spread (pos : 0 < δ) (B : Finset X) :
    prob (w.law pos) (fun v => B ⊆ w.core.D v) ≤ δ^B.card := by
  rcases B.eq_empty_or_nonempty with e|ne
  · simp [e,prob,Law.const]
  · apply (w.limited pos ne).trans; unfold rate; split <;> [positivity; exact le_rfl]

theorem cap (pos : 0 < δ) : Capped (w.law pos) w.core.D δ := by
  intro x; simpa only [singleton_subset_iff,card_singleton,pow_one] using w.spread pos {x}

private theorem member {V : Type} [Fintype V] (p : Law V) (E : V → Prop) (v : V) (hv : E v) :
    p.wt v ≤ prob p E := by
  rw [prob_mass]
  exact single_le_sum (f := p.wt) (fun x _ => p.pos x) (mem_filter.mpr ⟨mem_univ v,hv⟩)

theorem legal (pos : 0 < δ) {v : w.core.V} (h : 0 < (w.law pos).wt v) : w.allows (w.core.D v) := by
  intro B sub ne ban
  have z := w.limited pos ne
  rw [rate,ite_eq_left ban] at z
  exact h.not_ge ((member _ _ v sub).trans z)

theorem limit (pos : 0 < δ) {v : w.core.V} (ok : w.allows (w.core.D v))
    (slack : ∀ B ⊆ w.core.D v, B.Nonempty → prob (w.law pos) (fun r => B ⊆ w.core.D r) < δ^B.card) :
    (w.law pos).avg (w.core.score v) ≤ 1/2 := by
  apply deviation (w.opt pos) w.core.pair
  intro B h
  have ne := nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  have sub := (w.constrain ne v).mp h
  rw [rate,ite_eq_right (ok _ sub ne)]
  simpa only [prob,w.constrain ne] using slack _ sub ne

def game (pos : 0 < δ) : Spread.Game X w.core.V where
  w := (w.law pos).wt
  pos := (w.law pos).pos
  total := (w.law pos).total
  patch := w.core.D
  k := δ⁻¹
  rate := inv_pos.mpr pos

def charge (T u : ℕ) : ℝ := 1/(2*T*u)

def good (pos : 0 < δ) (T : ℕ) := (w.game pos).Good (charge T (U s t))

theorem potential (pos : 0 < δ) (tp : 0<T) {S : Finset X} (g : w.good pos T S)
    (size : S.card ≤ T*U s t) : (w.game pos).phi S ≤ 3/2 := by
  have h : (0:ℝ) < U s t := by exact_mod_cast (show 0 < U s t by unfold U; omega)
  have k : (S.card:ℝ) ≤ (T:ℝ)*U s t := by exact_mod_cast size
  apply ((w.game pos).potential g).trans
  unfold charge; rw [← mul_div_assoc,mul_one]
  have a : (S.card:ℝ)/(2*T*U s t) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem future_limit (pos : 0 < δ) (tp : 0<T) {S : Finset X} (g : w.good pos T S)
    (size : S.card ≤ T*U s t) (ok : w.allows S) (v : w.core.V) (sub : w.core.D v ⊆ S) :
    (w.law pos).avg (w.core.score v) ≤ 1/2 := by
  apply w.limit pos (w.down ok sub)
  intro B e ne
  have a := (w.game pos).slack (e.trans sub) ne (lt_of_le_of_lt (w.potential pos tp g size) (by norm_num))
  simp only [game,inv_pow,← div_eq_mul_inv,div_lt_iff₀ (pow_pos pos _),one_mul] at a
  rw [prob_mass,mass,sum_filter]
  refine lt_of_eq_of_lt (sum_congr rfl ?_) a
  intro i _
  by_cases h : B ⊆ w.core.D i <;> simp [h]

def blocked (S : Finset X) := univ.filter fun x => ¬ w.allows (insert x S)

def costly (pos : 0 < δ) (T : ℕ) (S : Finset X) :=
  univ.filter fun x => charge T (U s t) < (w.game pos).cost S x

theorem costly_bound (pos : 0 < δ) (tp : 0<T) {S : Finset X} (g : w.good pos T S)
    (size : S.card ≤ T*U s t) : ((w.costly pos T S).card:ℝ)*δ ≤ 3*T*(U s t:ℝ)^2 := by
  let B := w.costly pos T S
  have a := (w.game pos).total_cost S B (U s t) w.core.D_size
  have z := (sum_le_sum (s := B) (f := fun _ => charge T (U s t)) (g := (w.game pos).cost S)
    fun x h => ((mem_filter.mp h).2).le).trans a
  rw [sum_const,nsmul_eq_mul] at z
  have h : (0:ℝ) < U s t := by exact_mod_cast (show 0 < U s t by unfold U; omega)
  have y := z.trans (mul_le_mul_of_nonneg_left (w.potential pos tp g size)
    (mul_nonneg h.le (w.game pos).rate.le))
  change (B.card:ℝ)*(1/(2*T*U s t)) ≤ (U s t:ℝ)*δ⁻¹*(3/2) at y
  field_simp at y
  change (B.card:ℝ)*δ ≤ _
  linarith

/-- `Evidence` bounds every admissible extension, not only the sampled one.
It is preserved by arbitrary supported distinguished moves. -/
def Evidence (T i : ℕ) (δ : ℝ) :=
  (w.core.fixed.card:ℝ)*δ ≤ 6*i*U s t ∧ ∀ S, w.allows S → S.card ≤ (T-i)*U s t →
    ((w.blocked S).card:ℝ)*δ ≤ 3*i*T*(U s t:ℝ)^2

def step (pos : 0 < δ) (T : ℕ) (v : w.core.V) : World P where
  core := ⟨w.core.patch v w.core.base,w.core.fixed ∪ w.core.heavy (w.law pos) δ ∪
    w.core.localHeavy (w.law pos) δ v⟩
  ban := univ.filter fun B => ¬ (w.allows (w.core.D v ∪ B) ∧ w.good pos T B)

theorem step_iff (pos : 0 < δ) {v : w.core.V} (ok : w.allows (w.core.D v)) (T : ℕ) (S : Finset X) :
    (w.step pos T v).allows S ↔ w.allows (w.core.D v ∪ S) ∧ w.good pos T S := by
  constructor
  · intro a
    rcases S.eq_empty_or_nonempty with e|ne
    · rw [e,union_empty]; exact ⟨ok,fun B h b => False.elim (b.ne_empty (subset_empty.mp h))⟩
    exact of_not_not fun no => a _ (Subset.refl _) ne (mem_filter.mpr ⟨mem_univ _,no⟩)
  · rintro ⟨a,b⟩ B h _ e
    exact (mem_filter.mp e).2 ⟨w.down a (union_subset_union (Subset.refl _) h),(w.game pos).hereditary b h⟩

theorem advance (pos : 0 < δ) {v : w.core.V} (ok : w.allows (w.core.D v))
    (hi : i<T) (ev : w.Evidence T i δ) : (w.step pos T v).Evidence T (i+1) δ := by
  constructor
  · obtain ⟨a,b⟩ := w.core.weight (w.law pos) δ
    have z := (card_union_le (w.core.fixed ∪ w.core.heavy (w.law pos) δ)
      (w.core.localHeavy (w.law pos) δ v)).trans (Nat.add_le_add (card_union_le ..) le_rfl)
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr z) pos.le
    dsimp only [step]
    push_cast at h ⊢; linarith [ev.1,b v]
  intro S hs size
  obtain ⟨accept,g⟩ := (w.step_iff pos ok T S).mp hs
  have sub : (w.step pos T v).blocked S ⊆ w.blocked (w.core.D v ∪ S) ∪ w.costly pos T S := by
    intro x h
    by_contra no
    have left : w.allows (insert x (w.core.D v ∪ S)) := by_contra fun n => no
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,n⟩))
    have right : (w.game pos).cost S x ≤ charge T (U s t) := le_of_not_gt fun n => no
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,n⟩))
    apply (mem_filter.mp h).2
    rw [w.step_iff pos ok,union_insert]
    exact ⟨left,(w.game pos).extend g right⟩
  have old := ev.2 _ accept ((card_union_le ..).trans ((Nat.add_le_add (w.core.D_size v) size).trans
    (by rw [← one_add_mul,show 1+(T-(i+1))=T-i by omega])))
  have new := w.costly_bound pos (by omega : 0 < T) g
    (size.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans
    (card_union_le ..))) pos.le
  push_cast at h ⊢; linarith

def elite (pos : 0 < δ) := Elite (w.law pos) w.core.score (Strong (w.law pos) w.core.score w.core.Bad)

theorem enough (pos : 0 < δ) (tiny : (U s t:ℝ)*δ ≤ 0.000001) (hi : i<T) (ev : w.Evidence T i δ)
    (room : (t:ℝ)*δ+6*T*U s t+3*(T:ℝ)^2*(U s t:ℝ)^2 < Fintype.card X*δ) :
    0.01 ≤ prob (w.law pos) (w.elite pos) := by
  let p := w.law pos
  let ban := w.core.heavy p δ ∪ w.blocked ∅
  have c : w.core.fixed.card+t+ban.card < Fintype.card X := by
    have z := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_union_le
      (w.core.heavy p δ) (w.blocked ∅))) pos.le
    have r : (i:ℝ)+1 ≤ T := by exact_mod_cast hi
    have a := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) (U s t))
    have b := mul_le_mul_of_nonneg_right r (show 0 ≤ (T:ℝ)*(U s t:ℝ)^2 by positivity)
    have e : ((w.core.fixed.card+t+ban.card:ℕ):ℝ)*δ < Fintype.card X*δ := by
      unfold ban; push_cast at z ⊢
      linarith [ev.1,ev.2 ∅ w.empty (by simp),(w.core.weight p δ).1,
        show 0 ≤ (T:ℝ)*(U s t:ℝ)^2 by positivity]
    exact_mod_cast lt_of_mul_lt_mul_right e pos.le
  have limit (v : w.core.V) (ok : ¬ Touch (w.core.D v) ban) (one : (w.core.D v).card ≤ 1) :
      p.avg (w.core.score v) ≤ 1/2 := by
    have singleton (B : Finset X) (sub : B ⊆ w.core.D v) (ne : B.Nonempty) : ∃ x, B = {x} :=
      card_eq_one.mp (le_antisymm ((card_le_card sub).trans one) (card_pos.mpr ne))
    apply w.limit pos
    · intro B sub ne
      obtain ⟨x,rfl⟩ := singleton B sub ne
      have a : x ∉ w.blocked ∅ := fun h => ok ⟨x,sub (mem_singleton_self _),mem_union_right _ h⟩
      have u : w.allows {x} := by_contra fun h => a (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact u _ (Subset.refl _) ne
    intro B sub ne
    obtain ⟨x,rfl⟩ := singleton B sub ne
    simp only [singleton_subset_iff,card_singleton,pow_one]
    exact lt_of_le_of_lt (prob_mono _ fun r h => w.core.sub r h) (w.core.light fun b =>
      ok ⟨x,sub (mem_singleton_self _),mem_union_left _ b⟩)
  have atoms := w.core.light_atom (w.cap pos) pos.le tiny ban subset_union_left limit c
  have moment := second_moment p _ _ _ _ (w.cap pos) pos.le tiny w.core.W_size w.core.nn atoms w.core.coherent
  have conf := w.core.conflict_mass (w.cap pos) pos.le
  exact many_elite _ _ _ w.core.pair w.core.nn (many_strong _ _ _ w.core.pair w.core.nn moment (by linarith))

#print axioms legal
#print axioms future_limit
#print axioms advance
#print axioms enough
end World
end JointProbes.Linear
