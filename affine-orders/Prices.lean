module

public import FiniteGame
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! A finite game on records and tests. No assumption about the number of records. -/
namespace AffineOrders
open Separate
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I]

def Law.map {A B : Type} [Fintype A] [Fintype B] (p : Law A) (f : A → B) : Law B :=
  Law.mix (fun i => ⟨fun j => if f i = j then 1 else 0,
    by intro; split <;> norm_num, by simp⟩) p

theorem mapped {A B : Type} [Fintype A] [Fintype B] (p : Law A) (f : A → B) (g : B → ℝ) :
    (Law.map p f).avg g = p.avg (fun i => g (f i)) := by
  unfold Law.map
  rw [Law.mixed]
  simp [Separate.Law.avg, ite_mul]

/-- Either price all the replies or draw one that is cheap against every test. -/
theorem alternative [Nonempty I] (C : V → I → ℝ) (R : V → Prop)
    (no : ¬ ∃ p : Law I, ∀ v, R v → 1 ≤ p.avg (C v)) :
    ∃ q : Law V, (∀ i, q.avg (fun v => C v i) < 1) ∧
      ∀ f g : V → ℝ, (∀ v, R v → f v ≤ g v) → q.avg f ≤ q.avg g := by
  let B := {v // R v}
  have : Nonempty B := by
    by_contra h
    apply no
    let i := Classical.arbitrary I
    exact ⟨⟨fun j => if i = j then 1 else 0, by intro; split <;> norm_num, by simp⟩,
      fun v hv => (h ⟨⟨v,hv⟩⟩).elim⟩
  let u (x y : B × I) := (1 + C y.1.val x.2 - C x.1.val y.2) / 2
  obtain ⟨p,hp⟩ := minimax u (by intros; unfold u; linarith)
  have h : ∃ v, R v ∧ (Law.map p Prod.snd).avg (C v) < 1 := by
    by_contra! h
    exact no ⟨_, h⟩
  obtain ⟨v,hv,h⟩ := h
  rw [mapped] at h
  refine ⟨Law.map p (fun x => x.1.val), fun i => ?_, fun f g hfg => ?_⟩
  · rw [mapped]
    have z := hp (⟨v,hv⟩,i)
    have e : p.avg (fun x => 1 + C x.1.val i) =
        p.avg (fun x => 2 * u (⟨v,hv⟩,i) x + C v x.2) := by
      congr 1; funext x; unfold u; dsimp; ring
    rw [p.add, p.const, p.add, p.scale] at e
    linarith
  · rw [mapped, mapped]
    exact p.mono fun x => hfg _ x.1.property

private def tri (p : Law V) (f : V → V → V → ℝ) :=
  p.avg fun x => p.avg fun y => p.avg (f x y)

private theorem rot (p : Law V) (f : V → V → V → ℝ) :
    tri p (fun x y z => f y z x) = tri p f := by
  unfold tri
  rw [p.swap p (fun x y => p.avg fun z => f y z x)]
  exact congrArg p.avg (funext fun y => p.swap p fun x z => f y z x)

private theorem strict [Nonempty V] (p : Law V) {f : V → ℝ} {a : ℝ} (h : ∀ x, f x < a) :
    p.avg f < a := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ((p.mono fun y => hx y (Finset.mem_univ _)).trans_eq (p.const _)).trans_lt (h x)

/-- A disjoint beating reply must carry one unit of some mixture of test prices. -/
theorem blocker [Nonempty V] [Nonempty I] (C : V → I → ℝ) (R : V → V → Prop)
    (w : V → V → ℝ) (a : V → V → ℝ) (b : V → V → V → ℝ)
    (pos : ∀ x y, 0 ≤ w x y) (pair : ∀ x y, w x y + w y x ≤ 1)
    (small : ∀ p : Law V, (∀ i, p.avg (fun x => C x i) < 1) →
      (∀ x, p.avg (a x) < 1/20) ∧ (∀ x y, p.avg (b x y) < 2/20))
    (full : ∀ x y, 1 ≤ w x y + w y x + a x y)
    (three : ∀ x y z, (w x y + w y x) * (1 - b x y z) ≤
      w x y * w x z + w y z * w y x + w z x * w z y)
    (lift : ∀ x y, R x y → ∀ z, w x z ≤ w y z + b x y z) :
    ∃ x, ∃ p : Law I, ∀ y, R x y → 1 ≤ p.avg (C y) := by
  by_contra no
  choose q thin supported using fun x => alternative C (R x) (fun h => no ⟨x,h⟩)
  let u (s t : V) := (q s).avg fun x => (q t).avg (w x)
  have up (s t : V) : u s t + u t s ≤ 1 := by
    unfold u
    rw [(q t).swap (q s) w, ← Law.add]
    apply le_trans _ ((q s).const 1).le
    apply Law.mono; intro x
    rw [← Law.add]
    exact ((q t).mono (pair x)).trans_eq ((q t).const 1)
  obtain ⟨d,hd⟩ := minimax u up
  let p := Law.mix q d
  obtain ⟨ha,hb⟩ := small p fun i => (Law.mixed q d _).le.trans_lt
    (strict d fun x => thin x i)
  let s (x : V) := p.avg (w x)
  have cap (x : V) : (q x).avg s ≤ 1/2 := by
    have e : s = fun y => d.avg fun t => (q t).avg (w y) := funext fun y => Law.mixed q d (w y)
    rw [e, (q x).swap d (fun y t => (q t).avg (w y))]
    exact hd x
  have upper (x : V) : s x < 3/5 := by
    have h := supported x (fun _ => s x) (fun y => s y + p.avg (b x y)) (by
      intro y hy
      have l := p.mono (lift x y hy)
      rw [p.add] at l
      exact l)
    rw [Law.const, Law.add] at h
    linarith [cap x, strict (q x) (hb x)]
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have sq : p.avg (fun x => s x * s x) ≤ s v * p.avg s := by
    rw [← Law.scale]
    exact p.mono fun x => mul_le_mul_of_nonneg_right (hv x (Finset.mem_univ _))
      ((p.const 0).symm.le.trans (p.mono (pos x)))
  have mean : 0 < p.avg s := by
    have l := p.mono (f := fun _ => 1) (g := fun x => p.avg fun y => w x y + w y x + a x y)
      (fun x => (p.const 1).symm.le.trans (p.mono (full x)))
    simp only [Law.add, Law.const] at l
    rw [← p.swap p w] at l
    unfold s; linarith [strict p ha]
  let f (x y z : V) := w x y * w x z
  have e : tri p f = p.avg (fun x => s x * s x) := by
    unfold tri f
    congr 1; funext x
    simp only [Law.scale]
    change p.avg (fun y => w x y * s x) = s x * s x
    rw [show (fun y => w x y * s x) = fun y => s x * w x y from funext fun _ => mul_comm _ _,
      Law.scale]
  have cond (x y : V) : 9/10 * (w x y + w y x) ≤
      p.avg fun z => f x y z + f y z x + f z x y := by
    apply le_trans _ (p.mono (three x y))
    rw [Law.scale]
    have sub : p.avg (fun z => 1 - b x y z) = 1 - p.avg (b x y) := by
      have e : (fun z => 1 - b x y z) = fun z => 1 + (-1) * b x y z := by
        funext z; ring
      rw [e, Law.add, Law.const, Law.scale]; ring
    rw [sub, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hb x y]) (add_nonneg (pos x y) (pos y x))
  have h := p.mono fun x => p.mono (cond x)
  simp only [Law.add, Law.scale] at h
  rw [← p.swap p w] at h
  change 9/10 * (p.avg s + p.avg s) ≤ tri p f + tri p (fun x y z => f y z x) +
    tri p (fun x y z => f z x y) at h
  rw [rot p (fun x y z => f y z x), rot p f, e] at h
  linarith [mul_lt_mul_of_pos_right (upper v) mean]

#print axioms alternative
#print axioms blocker
end
end AffineOrders
