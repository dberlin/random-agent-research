import IsolationThreshold
import Mathlib.Analysis.SpecificLimits.Basic

/-! A semantic Boolean circuit calculus. The share rule is a let-binding:
    a computed wire can be used any number of times downstream. Threshold gates
    are charged for every pin, and can be replaced by polynomial-size adders.
    The index type of a list does not supply any operations on the input. -/
namespace Half
open Filter
noncomputable section

inductive Net {X : Type} : ((X → Bool) → Prop) → (X → Bool) → ℕ → Prop where
  | wire {env f} (h : env f) : Net env f 1
  | const {env} (b : Bool) : Net env (fun _ => b) 1
  | neg {env f s} (a : Net env f s) : Net env (fun x => !(f x)) (s+1)
  | agree {env f g s t} (a : Net env f s) (b : Net env g t) :
      Net env (fun x => f x == g x) (s+t+1)
  | threshold {env} {I : Type} (l : List I) (f : I → X → Bool) (k s : ℕ)
      (bound : k ≤ l.length + 1) (bits : ∀ i ∈ l, Net env (f i) s) :
      Net env (fun x => decide (k ≤ l.countP (fun i => f i x))) (l.length * (s+1) + 1)
  | share {env f g s t} (a : Net env f s)
      (body : Net (fun h => env h ∨ h = f) g t) : Net env g (s+t)
  | weaken {env f s t} (a : Net env f s) (h : s ≤ t) : Net env f t

def inputs (n : ℕ) (f : Tag n → Bool) := ∃ i, f = fun x => x i

def joint (n q : ℕ) (f : Tag n × Tag q → Bool) :=
  (∃ i, f = fun x => x.1 i) ∨ (∃ j, f = fun x => x.2 j)

/-- Polynomial growth, with arbitrary finite exceptions. -/
def Poly (u : ℕ → ℕ) := ∃ C k : ℕ, ∀ᶠ n in atTop, u n ≤ C * n^k

theorem Poly.fixed (a : ℕ) : Poly (fun _ => a) := ⟨a,0,by simp⟩
theorem Poly.index : Poly (fun n => n) := ⟨1,1,by simp⟩

variable {u v : ℕ → ℕ}

theorem Poly.add (hu : Poly u) (hv : Poly v) : Poly (fun n => u n + v n) := by
  obtain ⟨a,i,ha⟩ := hu
  obtain ⟨b,j,hb⟩ := hv
  refine ⟨a+b,i+j,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with n hn hn' hn1
  rw [add_mul]
  exact Nat.add_le_add (hn.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hn1 (by omega))))
    (hn'.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hn1 (by omega))))

theorem Poly.mul (hu : Poly u) (hv : Poly v) : Poly (fun n => u n * v n) := by
  obtain ⟨a,i,ha⟩ := hu
  obtain ⟨b,j,hb⟩ := hv
  refine ⟨a*b,i+j,?_⟩
  filter_upwards [ha,hb] with n hn hn'
  exact (Nat.mul_le_mul hn hn').trans_eq (by rw [pow_add]; ring)

theorem Poly.tags (hu : Poly u) : ∀ᶠ n in atTop, 2 * u n < 2^n := by
  obtain ⟨C,k,h⟩ := hu
  have hlim := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (by norm_num : (1:ℝ) < 2)).const_mul_left (2*(C:ℝ))
  filter_upwards [h,hlim.def (show (0:ℝ) < 1/2 by norm_num)] with n hn hsmall
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*(C:ℝ)*(n:ℝ)^k),
    abs_of_pos (by positivity : (0:ℝ) < 2^n)] at hsmall
  have hlt : 2*(C:ℝ)*(n:ℝ)^k < 2^n := by linarith [show (0:ℝ) < 2^n by positivity]
  rw [mul_assoc] at hlt
  exact (Nat.mul_le_mul_left 2 hn).trans_lt (by exact_mod_cast hlt)

abbrev Language := ∀ n, Tag n → Prop

def Ppoly (L : Language) := ∃ s, Poly s ∧ ∀ᶠ n in atTop,
  ∃ f, Net (inputs n) f (s n) ∧ ∀ x, f x = true ↔ L n x

def Efficient {q : ℕ → ℕ} (V : ∀ n, Tag n → Tag (q n) → Prop) :=
  ∃ s, Poly s ∧ ∀ᶠ n in atTop,
    ∃ f, Net (joint n (q n)) f (s n) ∧ ∀ x w, f (x,w) = true ↔ V n x w

def NPpoly (L : Language) := ∃ q, Poly q ∧ ∃ V : ∀ n, Tag n → Tag (q n) → Prop,
  Efficient V ∧ ∀ n x, L n x ↔ ∃ w, V n x w

/-- Restrict the pruner to an ordered tagged pool with only one varying source.
    The query point, coins, source index and all other inputs are constants.
    This interface needs only each fixed restriction to have a small circuit. -/
def Wired {q n : ℕ} {Ω : Type} (pr : Judge n q n Ω) (size : ℕ) :=
  ∀ (h : Hashes n q) (pool : Slot n → Source n q) (i : Slot n) (r : Ω)
    (a : Assignment n (Tag q)) (j : Levels q) (t : Trials n),
      Net (inputs n) (fun x => pr h (Function.update pool i (x,j,t)) r a) size

/-- Only exact-two success is needed, even on these restricted verifier families.
    The gap and size bounds must hold simultaneously for every frozen context. -/
def PairPruning := ∀ (q : ℕ → ℕ) (V : ∀ n, Tag n → Tag (q n) → Prop),
  Poly q → Efficient V → ∃ A size, Poly A ∧ Poly size ∧ ∀ᶠ n in atTop,
    2 ≤ A n ∧ ∃ (Ω : Type) (_ : Fintype Ω) (ρ : Law Ω) (pr : Judge n (q n) n Ω),
      Wired pr (size n) ∧ ∀ h, Successful (restricted (V n) h) (fun _ => false) ρ
        (pr h) (1/2 + 1/(A n : ℝ))

def bound (n q A s : ℕ) := ((q+3) * (4*(n+1))) * (listBound n q n A * (s+s+1+1) + 1 + 1) + 1

theorem bound_poly {q A s : ℕ → ℕ} (hq : Poly q) (ha : Poly A) (hs : Poly s) :
    Poly (fun n => bound n (q n) (A n) (s n)) := by
  unfold bound listBound repetitions sourceBits
  repeat' first | exact hq | exact ha | exact hs | exact Poly.index | apply Poly.fixed |
    apply Poly.add | apply Poly.mul

theorem wired_circuit {q n A s : ℕ} {Ω : Type} (pr : Judge n q n Ω) (hw : Wired pr s)
    (h : Hashes n q) (l : List (Advice n q n Ω)) (k : ℕ)
    (hl : l.length ≤ listBound n q n A) (hk : k ≤ l.length + 1) :
    ∃ f, Net (inputs n) f (bound n q A s) ∧ ∀ x, f x = true ↔ accepts pr h l k x := by
  classical
  let ix := (Finset.univ : Finset (Levels q × Trials n)).toList
  let gate := fun jt : Levels q × Trials n => fun x : Tag n =>
    decide (k ≤ votes (pr h) l (x,jt.1,jt.2))
  have each (jt : Levels q × Trials n) : Net (inputs n) (gate jt) (l.length * (s+s+1+1) + 1) := by
    let bit := fun a : Advice n q n Ω => fun x : Tag n =>
      let g := pr h (Function.update a.pool a.pos (x,jt.1,jt.2)) a.seed
      g a.x == g a.y
    exact Net.threshold l bit k (s+s+1) hk fun a _ =>
      Net.agree (hw h a.pool a.pos a.seed a.x jt.1 jt.2) (hw h a.pool a.pos a.seed a.y jt.1 jt.2)
  refine ⟨_, (Net.threshold ix gate 1 _ (by omega) (fun jt _ => each jt)).weaken ?_, ?_⟩
  · simp only [ix, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Levels,
      Trials, Fintype.card_fin, bound]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _) _)) _
  · intro x
    rw [decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff]
    simp [ix, gate, accepts]

/-- The nonuniform conclusion holds even for verifiers with polynomial advice. -/
theorem collapse (pruning : PairPruning) (L : Language) (hL : NPpoly L) : Ppoly L := by
  obtain ⟨q,hq,V,hV,spec⟩ := hL
  obtain ⟨A,s,ha,hs,ok⟩ := pruning q V hq hV
  refine ⟨fun n => bound n (q n) (A n) (s n), bound_poly hq ha hs, ?_⟩
  filter_upwards [ok,ha.tags] with n hn hd
  obtain ⟨hA,Ω,inst,ρ,pr,hw,hp⟩ := hn
  obtain ⟨h,l,k,hl,hk,hdec⟩ := exact_two_to_decision (V n) ρ pr hA hd hp
  obtain ⟨f,hf,he⟩ := wired_circuit pr hw h l k hl hk
  exact ⟨f,hf,fun x => (he x).trans ((hdec x).trans (spec n x).symm)⟩

end
end Half
