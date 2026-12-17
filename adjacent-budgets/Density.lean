module
public import Plant

@[expose] public section
namespace Adjacent.Hash
open Finset Filter Layout Protocol Product Adjacent.Uniform
open scoped Classical
noncomputable section

variable {s i : ℕ} {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]

def size (f : Word s → Word s) (x : Word s) := count (fun u => f u = f x)
def rank (f : Word s → Word s) (x : Word s) := Nat.log 2 (size f x)

theorem count_pos_of (P : X → Prop) (x : X) (hx : P x) : count P ≠ 0 := by
  exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)

theorem size_pos (f : Word s → Word s) (x : Word s) : size f x ≠ 0 :=
  count_pos_of (fun u => f u = f x) x rfl

theorem rank_bounds (f : Word s → Word s) (x : Word s) :
    2^rank f x ≤ size f x ∧ size f x < 2^(rank f x+1) ∧ rank f x ≤ s := by
  have hlo := Nat.pow_log_le_self 2 (size_pos f x)
  refine ⟨hlo,Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  have h : size f x ≤ 2^s :=
    (show size f x ≤ Fintype.card (Word s) from card_le_univ _).trans (by simp [Word])
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (size_pos f x)
    (h.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))))

theorem rank_le (f : Word s → Word s) (x : Word s) : rank f x ≤ height s :=
  (rank_bounds f x).2.2.trans (Nat.le_add_right ..)

def retained (f : Word s → Word s) (x : Word s) (r : Raw s) :=
  isolated (rank_le f x) f (f x) ((trim (rank_le f x)) r).1

def posed (p : Code s) (f : Word s → Word s) (x : Word s) (r : Raw s) :=
  plant p (rank_le f x) (f x) ((trim (rank_le f x)) r).1

theorem sampled_first (e : X ≃ Y × Ω) (P : Y → Prop) :
    count (fun x => P (e x).1) = count P * Fintype.card Ω := by
  rw [← on_first P]
  apply Nat.le_antisymm
  · apply change_tape e
    exact fun _ h => h
  apply change_tape e.symm
  intro y h
  simpa only [Equiv.apply_symm_apply] using h

theorem planted_probability (f : Word s → Word s) (x : Word s) :
    3 * Fintype.card (Raw s) ≤ 8 * count (retained f x) := by
  let e := trim (rank_le f x)
  have h := output_isolation (rank_le f x) f (f x) (rank_bounds f x).1
  have countEq : count (retained f x) = count (isolated (rank_le f x) f (f x)) *
      Fintype.card (Word (height s-rank f x)) := sampled_first e _
  rw [countEq,Fintype.card_congr e,Fintype.card_prod,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

variable (sim : Simulator) (p : Code s)

theorem common_plant {j : ℕ} (h : i ≤ height s) (k : j ≤ height s)
    {x y : Word s} {r t : Raw s}
    (eq : plant p h x (trim h r).1 = plant p k y (trim k t).1)
    (hx : isolated h (command sim p) x (trim h r).1)
    (hy : isolated k (command sim p) y (trim k t).1) :
    x = y ∧ (trim h r).1 = (trim h t).1 := by
  have same := plant_labels eq
  subst j
  exact ⟨plant_unique sim eq hx hy,plant_same eq⟩

theorem same_rank {x y : Word s} {r t : Raw s}
    (eq : posed p (command sim p) x r = posed p (command sim p) y t)
    (hx : retained (command sim p) x r) (hy : retained (command sim p) y t) :
    command sim p x = command sim p y ∧
    (trim (rank_le (command sim p) x) r).1 = (trim (rank_le (command sim p) x) t).1 :=
  common_plant sim p (rank_le (command sim p) x) (rank_le (command sim p) y)
    (x := command sim p x) (y := command sim p y) (r := r) (t := t) eq hx hy

def posePair (z : Word s × Raw s × Ω) :=
  (posed p (command sim p) z.1 z.2.1,z.2.2)

omit [Fintype Ω] in
theorem fiber_bound (S : Finset (Word s × Raw s × Ω))
    (keep : ∀ z ∈ S, retained (command sim p) z.1 z.2.1)
    (fixed : ∀ z ∈ S, ∀ t ∈ S, posePair sim p z = posePair sim p t) :
    S.card ≤ 2^(height s+1) := by
  by_cases hs : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨⟨x,r,u⟩,hx⟩ := hs
  let f := command sim p
  let e := trim (rank_le f x)
  let support := @Finset.filter (Word s) (fun z => f z = f x)
    (fun _ => Classical.propDecidable _) univ
  let tail := (univ : Finset (Word (height s - rank f x)))
  let send := fun z : Word s × Raw s × Ω => (z.1,(e z.2.1).2)
  have info : ∀ z ∈ S, f z.1 = f x ∧ (e z.2.1).1 = (e r).1 ∧ z.2.2 = u := by
    intro z hz
    have eq := fixed (x,r,u) hx z hz
    have shared := same_rank sim p (x := x) (y := z.1) (r := r) (t := z.2.1)
      (congrArg Prod.fst eq) (keep (x,r,u) hx) (keep z hz)
    have coins : u = z.2.2 := congrArg Prod.snd eq
    exact ⟨shared.1.symm,shared.2.symm,coins.symm⟩
  have inj : Set.InjOn send ↑S := by
    intro a ha b hb eq
    have ea := (info a ha).2
    have eb := (info b hb).2
    have seed := congrArg Prod.fst eq
    have suffixEq := congrArg Prod.snd eq
    exact Prod.ext seed (Prod.ext (e.injective (Prod.ext (ea.1.trans eb.1.symm) suffixEq))
      (ea.2.trans eb.2.symm))
  have bound : S.card ≤ (support ×ˢ tail).card := by
    apply card_le_card_of_injOn send _ inj
    intro z hz
    have introSupport (P : Word s → Prop) (a : Word s) (ha : P a) :
        a ∈ @Finset.filter (Word s) P (fun _ => Classical.propDecidable _) univ :=
      mem_filter.mpr ⟨mem_univ _,ha⟩
    exact mem_product.mpr ⟨introSupport _ _ (info z hz).1,mem_univ _⟩
  have sc : support.card ≤ size f x := le_rfl
  apply bound.trans
  rw [card_product,show tail.card = 2^(height s-rank f x) by simp [tail,Word]]
  apply le_trans (Nat.mul_le_mul_right _ (sc.trans (rank_bounds f x).2.1.le))
  rw [← pow_add,show rank f x+1+(height s-rank f x) = height s+1 by have := rank_le f x; omega]

theorem bounded_transfer (P : X → Prop) (B : Y → Prop) (φ : X → Y) (K : ℕ)
    (map : ∀ x, P x → B (φ x))
    (fibers : ∀ S : Finset X, (∀ x ∈ S, P x) → (∀ x ∈ S, ∀ z ∈ S, φ x = φ z) → S.card ≤ K) :
    count P ≤ count B * K := by
  apply density (univ.filter P) (univ.filter B) φ K
  · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,map _ (mem_filter.mp hx).2⟩
  intro y _
  apply fibers
  · exact fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  exact fun _ hx _ hz => (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm

/-- Includes the full random tape in the map. No success conditioning and
no independent solver error assumption are needed. -/
theorem planted_density (bad : Query s × Ω → Prop) :
    count (fun u : Word s × Raw s × Ω =>
      retained (command sim p) u.1 u.2.1 ∧ bad (posePair sim p u)) ≤
      count bad * 2^(height s+1) := by
  apply bounded_transfer _ bad (posePair sim p) _ (fun _ h => h.2)
  exact fun S h => fiber_bound sim p S (fun z hz => (h z hz).1)

theorem clog_bound {x : ℕ} (hx : 1 ≤ x) : 2^Nat.clog 2 x ≤ 2*x := by
  by_cases he : x = 1
  · simp [he]
  have lt := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < x by omega)
  have h : Nat.clog 2 x ≠ 0 := by
    intro e
    have t := Nat.le_pow_clog (by decide : 1 < 2) x
    rw [e,pow_zero] at t; omega
  have e : (Nat.clog 2 x).pred+1 = Nat.clog 2 x := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h)
  calc
    _ = 2^((Nat.clog 2 x).pred+1) := by rw [e]
    _ ≤ _ := by rw [pow_succ]; omega

theorem density_scale (hs : 2 ≤ s) :
    2^(height s+1) * Fintype.card (Query s × Ω) ≤
      (600000*s^4) * Fintype.card (Word s × Raw s × Ω) := by
  let d := Nat.clog 2 (64*(s+2))
  have hd : 2^d ≤ 256*s := (clog_bound (by omega : 1 ≤ 64*(s+2))).trans (by omega)
  have hd' : d ≤ 64*(s+2) := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hh : height s+1 ≤ 130*s := by change s+d+1 ≤ _; omega
  have h₁ : 2^Nat.clog 2 s ≤ 2*s := clog_bound (by omega)
  have h₂ : 2^Nat.clog 2 (height s+1) ≤ 260*s := (clog_bound (Nat.succ_pos _)).trans (by omega)
  have ratio : 2^prefixWidth s * (2^d * 2) ≤ 600000*s^4 := by
    unfold prefixWidth
    rw [pow_add,Nat.mul_comm 2 (Nat.clog 2 s),pow_mul]
    calc
      _ ≤ (2*s)^2 * (260*s) * (256*s*2) := by gcongr
      _ = 532480*s^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have q : Fintype.card (Query s) = 2^prefixWidth s * Fintype.card (Raw s) := by
    have e : header s = prefixWidth s + (height s*s + height s*s + height s) := by
      unfold header prefixWidth; ring
    simp only [Query,Raw,Trial,Pair,Matrix,Batch,Word,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,e,← pow_mul,← pow_add]
    ring
  have hscale : 2^(height s+1) = 2^s*(2^d*2) := by
    change 2^(s+d+1) = _
    rw [pow_succ,pow_add,Nat.mul_assoc]
  rw [Fintype.card_prod,q,hscale,Fintype.card_prod (α := Word s),
    Fintype.card_prod (α := Raw s),show Fintype.card (Word s) = 2^s by simp [Word]]
  exact le_trans (le_of_eq (by
    show _ = 2^prefixWidth s * (2^d*2) * (2^s*(Fintype.card (Raw s) * Fintype.card Ω))
    ring)) (Nat.mul_le_mul_right _ ratio)

#print axioms density_scale
#print axioms planted_density
#print axioms planted_probability
end
end Adjacent.Hash
