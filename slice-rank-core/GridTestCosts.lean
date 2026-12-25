module

public import GridTestBox

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset Module FullPair.GridRanks

variable {n t q c : ℕ} {K J Z U : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin 4)) (Fin n) K t} {e : Positions 4 n ≃ J}
  {σ : Equiv.Perm (Fin 4)} {f : Table (Fin 4) (Fin n) K}

/-- Slice on the two low axes in the prescribed order. -/
def slice (σ : Equiv.Perm (Fin 4)) (h : q ≤ n) (g : Table (Fin 4) (Fin n) K)
    (i j : Fin n) (x y : Fin q) : K := g (pt σ (Fin.castLE h x) (Fin.castLE h y) i j)

def localAt (G : System (univ : Finset (Fin 4)) (Fin n) K t)
    (σ : Equiv.Perm (Fin 4)) (h : q ≤ n) (M : Fin q → Fin q → K) : Prop :=
  ∀ l, σ 2 ∈ G.D l → σ 3 ∈ G.D l → ∀ i j,
    (∑ x, ∑ y, M x y * slice σ h (G.g l) i j x y) = 0

private theorem off {I : Type} {D S : Finset I} {a : I} (h : a ∈ S \ D) : a ∉ D :=
  (mem_sdiff.mp h).2

omit [Field K] in
private theorem on_pt {D : Finset (Fin 4)} {g : Table (Fin 4) (Fin n) K} (dep : On D g)
    {a b i j a' b' i' j' : Fin n} (ha : σ 0 ∈ D → a = a') (hb : σ 1 ∈ D → b = b')
    (hi : σ 2 ∈ D → i = i') (hj : σ 3 ∈ D → j = j') :
    g (pt σ a b i j) = g (pt σ a' b' i' j') := by
  apply dep
  intro r hr
  obtain ⟨s,rfl⟩ := σ.surjective r
  rw [pt_at,pt_at]
  fin_cases s
  · exact ha hr
  · exact hb hr
  · exact hi hr
  · exact hj hr

/-- The free multiplier selecting one high pair isolates the entire low slice.
The local generator is independent of both high indices. -/
theorem slice_local (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Joint.Down positionIndex (pivots G e)) (kill : KillsProper G f)
    (σ : Equiv.Perm (Fin 4)) (h : q ≤ n)
    {i j : Fin n} (hi : q ≤ i.val) (hj : q ≤ j.val)
    (supp : ∀ x, f x ≠ 0 → x (σ 3) = j → x ∈ pivots G e) : localAt G σ h (slice σ h f i j) := by
  intro l hc hd u v
  let w := fun p : Positions 4 n => if p (σ 2) = i ∧ p (σ 3) = j then (1 : K) else 0
  have dep : On (G.D l) w := by
    intro p r hpr
    simp only [w,hpr _ hc,hpr _ hd]
  let E := fun s : Fin q × Fin q => pt σ (Fin.castLE h s.1) (Fin.castLE h s.2) i j
  have inj : Function.Injective E := by
    intro p r eq
    have he (k : Fin 4) := congrFun eq (σ k)
    simp only [E,pt_at] at he
    exact Prod.ext (Fin.castLE_injective h (he 0)) (Fin.castLE_injective h (he 1))
  rw [← kill l ⟨_,hc⟩ w dep]
  rw [← Fintype.sum_prod_type (f := fun s : Fin q × Fin q =>
    slice σ h f i j s.1 s.2 * slice σ h (G.g l) u v s.1 s.2)]
  apply Fintype.sum_of_injective E inj
  · intro p hp
    by_cases eq : p (σ 2) = i ∧ p (σ 3) = j
    · suffices f p = 0 by rw [this,zero_mul]
      by_contra ne
      have pEq : pt σ (p (σ 0)) (p (σ 1)) i j = p := by rw [← eq.1,← eq.2,pt_read]
      obtain ⟨ha,hb⟩ := low_pair size fixed down hi hj (pEq.symm ▸ supp p ne eq.2 :
        pt σ (p (σ 0)) (p (σ 1)) i j ∈ pivots G e)
      exact hp ⟨(⟨_,ha⟩,⟨_,hb⟩),pEq⟩
    · simp [w,eq]
  · intro s
    have hit : w (E s) = 1 := by simp [w,E]
    rw [Pi.mul_apply,hit,mul_one]
    exact congrArg (_ * ·) (on_pt (G.depends l) (σ := σ) (fun _ => rfl) (fun _ => rfl)
      (fun a => (off a hc).elim) (fun a => (off a hd).elim))

/-- Evaluation of each local test at every point of the `c × c` prefix,
on a family of genuine multiplier terms indexed by `U`. -/
def readings (σ : Equiv.Perm (Fin 4)) (h : q ≤ n) (hc : c ≤ n)
    (M : Z → Fin q → Fin q → K) (g : Table (Fin 4) (Fin n) K)
    (w : U → Table (Fin 4) (Fin n) K) (s : Test Z c) (v : U) : K :=
  ∑ x, ∑ y, M s.1 x y * slice σ h (g * w v) (Fin.castLE hc s.2.1) (Fin.castLE hc s.2.2) x y

private theorem no_three {D : Finset (Fin 4)} (small : D.card + 2 ≤ 4) {a b d : Fin 4}
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (ha : σ a ∈ D) (hb : σ b ∈ D) (hd : σ d ∈ D) :
    False := by
  have sub : {σ a,σ b,σ d} ⊆ D := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h := card_le_card sub
  simp [ab,ad,bd] at h
  omega

theorem contribution (fixed : ∀ j, (G.D j).card + 2 ≤ 4) (h : q ≤ n) (hc : c ≤ n)
    (M : Z → Fin q → Fin q → K) (loc : ∀ z, localAt G σ h (M z))
    (l : Fin t) (w : U → Table (Fin 4) (Fin n) K) (dep : ∀ v, On (G.D l) (w v)) :
    Contribution M (readings σ h hc M (G.g l) w) := by
  let D := G.D l
  let k (p : Fin c × Fin c) := if σ 2 ∈ D then p.1 else p.2
  let P (p : Fin c × Fin c) (a b : Fin n) := pt σ a b (Fin.castLE hc p.1) (Fin.castLE hc p.2)
  let T (r : Fin c) := P (r,r)
  let L := Fin.castLE h
  have read (p : Fin c × Fin c) (a b a' b' : Fin n) (v : U)
      (miss : σ 2 ∈ D → σ 3 ∈ D → False) (ha : σ 0 ∈ D → a = a') (hb : σ 1 ∈ D → b = b') :
      w v (P p a b) = w v (T (k p) a' b') := by
    apply on_pt (dep v) ha hb
    · intro ht; simp only [k,ite_eq_left (show σ 2 ∈ D from ht)]
    · intro ht; simp only [k,ite_eq_right (fun hu => miss hu ht)]
  have eq (s : Test Z c) (v : U) : readings σ h hc M (G.g l) w s v =
      ∑ x, ∑ y, M s.1 x y * (G.g l (P s.2 (L x) (L y)) * w v (P s.2 (L x) (L y))) := rfl
  by_cases both : σ 2 ∈ D ∧ σ 3 ∈ D
  · left
    funext s v
    have na : σ 0 ∉ D := fun a => no_three (σ := σ) (fixed l) (by decide) (by decide)
      (by decide) a both.1 both.2
    have nb : σ 1 ∉ D := fun b => no_three (σ := σ) (fixed l) (by decide) (by decide)
      (by decide) b both.1 both.2
    let i := Fin.castLE hc s.2.1
    let j := Fin.castLE hc s.2.2
    rw [eq]
    change _ = (0 : K)
    refine Eq.trans ?_ (show (∑ x, ∑ y, M s.1 x y * slice σ h (G.g l) i j x y) *
      w v (P s.2 i i) = 0 by rw [loc _ l both.1 both.2,zero_mul])
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← mul_assoc]
    exact congrArg (_ * ·) (on_pt (dep v) (σ := σ) (fun a => (na a).elim)
      (fun b => (nb b).elim) (fun _ => rfl) (fun _ => rfl))
  have miss : σ 2 ∈ D → σ 3 ∈ D → False := fun a b => both ⟨a,b⟩
  by_cases a : σ 0 ∈ D <;> by_cases b : σ 1 ∈ D
  · right; right; right; right
    by_cases zero : c = 0
    · subst c
      exact ⟨fun _ _ => 0,fun _ => 0,fun s => Fin.elim0 s.2.1⟩
    let r : Fin c := ⟨0,by omega⟩
    let i := Fin.castLE hc r
    have nc : σ 2 ∉ D := fun h' => no_three (σ := σ) (fixed l) (by decide) (by decide)
      (by decide) a b h'
    have nd : σ 3 ∉ D := fun h' => no_three (σ := σ) (fixed l) (by decide) (by decide)
      (by decide) a b h'
    refine ⟨fun z v => ∑ x, ∑ y, M z x y * w v (T r (L x) (L y)),
      fun p => G.g l (P p i i),fun s => ?_⟩
    funext v
    rw [eq,Pi.smul_apply,smul_eq_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hg : G.g l (P s.2 (L x) (L y)) = G.g l (P s.2 i i) := on_pt (G.depends l)
      (σ := σ) (fun u => (off u a).elim) (fun u => (off u b).elim)
      (fun _ => rfl) (fun _ => rfl)
    have hw : w v (P s.2 (L x) (L y)) = w v (T r (L x) (L y)) := on_pt (dep v)
      (σ := σ) (fun _ => rfl) (fun _ => rfl) (fun u => (nc u).elim) (fun u => (nd u).elim)
    rw [hg,hw,mul_left_comm]
  · right; right; left
    refine ⟨k,fun p y => G.g l (P p (Fin.castLE hc p.1) (L y)),
      fun r x v => w v (T r (L x) (Fin.castLE hc r)),fun s v => ?_⟩
    rw [eq,sum_comm]
    simp only [mul_sum,flip]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    have hg : G.g l (P s.2 (L x) (L y)) = G.g l (P s.2 (Fin.castLE hc s.2.1) (L y)) :=
      on_pt (G.depends l) (σ := σ) (fun u => (off u a).elim)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [hg,read _ _ _ (L x) (Fin.castLE hc (k s.2)) v miss (fun _ => rfl)
      (fun u => (b u).elim),mul_left_comm]
  · right; left
    refine ⟨k,fun p x => G.g l (P p (L x) (Fin.castLE hc p.1)),
      fun r y v => w v (T r (Fin.castLE hc r) (L y)),fun s v => ?_⟩
    rw [eq]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hg : G.g l (P s.2 (L x) (L y)) = G.g l (P s.2 (L x) (Fin.castLE hc s.2.1)) :=
      on_pt (G.depends l) (σ := σ) (fun _ => rfl) (fun u => (off u b).elim)
        (fun _ => rfl) (fun _ => rfl)
    rw [hg,read _ _ _ (Fin.castLE hc (k s.2)) (L y) v miss (fun u => (a u).elim)
      (fun _ => rfl),mul_left_comm]
  · right; right; right; left
    refine ⟨fun s => k s.2,fun r v => w v (T r (Fin.castLE hc r) (Fin.castLE hc r)),
      fun s => ∑ x, ∑ y, M s.1 x y * G.g l (P s.2 (L x) (L y)),fun s => ?_⟩
    funext v
    rw [eq,Pi.smul_apply,smul_eq_mul]
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [read _ _ _ (Fin.castLE hc (k s.2)) (Fin.castLE hc (k s.2)) v miss
      (fun u => (a u).elim) (fun u => (b u).elim),mul_assoc]

#check contribution
#print axioms contribution
#check slice_local
#print axioms slice_local
end SliceCore.Block.Joint.GridTest
