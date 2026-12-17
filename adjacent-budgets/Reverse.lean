module
public import Buckets

@[expose] public section
namespace Adjacent.Reverse
open Finset Filter Layout Protocol Adjacent.Uniform Hash Machine Portfolio Decision Adjacent.Runtime
variable {s n k e : ℕ}

abbrev Levels (s : ℕ) := Fin (height (2*s)+1)
abbrev Labels (s : ℕ) := Fin 2 × Label (height (2*s)+1) × Label (2*s)

def length (s : ℕ) := header s + (rawBits (2*s) +
  (1 + (Nat.clog 2 (height (2*s)+1) + Nat.clog 2 (2*s))))

def tagEquiv : Word 1 ≃ Fin 2 where
  toFun x := finTwoEquiv.symm (x 0)
  invFun t := fun _ => finTwoEquiv t
  left_inv x := funext fun i => by simp [Subsingleton.elim i (0 : Fin 1)]
  right_inv t := finTwoEquiv.symm_apply_apply t

def pack (s : ℕ) : Word (length s) ≃ Query s × Raw (2*s) × Labels s :=
  let fields : Word (1+(Nat.clog 2 (height (2*s)+1)+Nat.clog 2 (2*s))) ≃ Labels s :=
    (Hash.split _ _).trans (tagEquiv.prodCongr (Hash.split _ _))
  (Hash.split _ _).trans ((Equiv.refl _).prodCongr
    ((Hash.split _ _).trans ((rawTape _).prodCongr fields)))

def labels (s : ℕ) (tag : Fin 2) (i : Levels s) (j : Fin (2*s)) : Labels s :=
  (tag,label _ i.val,label _ j.val)

def accepts (s : ℕ) (u : Word (length s)) :=
  ∃ (tag : Fin 2) (i : Levels s) (j : Fin (2*s)),
    (pack s u).2.2 = labels s tag i j ∧
      Buckets.asks (Compute.policy s tag (pack s u).1) (pack s u).2.1 i j

def language : DistNP.Predicate := fun n x =>
  ∃ (s : ℕ) (h : length s = n), accepts s (castWord h.symm x)

theorem monotone_height {a b : ℕ} (h : a ≤ b) : height a ≤ height b :=
  Nat.add_le_add h (Nat.clog_mono_right _ (by omega))

theorem length_strict : StrictMono length := by
  intro a b hab
  have h : height a < height b := Nat.add_lt_add_of_lt_of_le hab (Nat.clog_mono_right _ (by omega))
  have h₁ := Nat.clog_mono_right 2 hab.le
  have h₂ := Nat.clog_mono_right 2 (Nat.add_le_add_right h.le 1)
  have h₃ := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hab.le)
  have h₄ := monotone_height (Nat.mul_le_mul_left 2 hab.le)
  have h₅ := Nat.clog_mono_right 2 (Nat.add_le_add_right h₄ 1)
  have h₆ : height a*(2*a+1) < height b*(2*b+1) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by omega : 0 < 2*a+1))
    exact Nat.mul_le_mul_left _ (by omega)
  unfold length header rawBits
  apply Nat.add_lt_add_of_lt_of_le
  · omega
  gcongr

def query (s : ℕ) (tag : Fin 2) (q : Query s) (r : Raw (2*s))
    (i : Levels s) (j : Fin (2*s)) := (pack s).symm (q,r,labels s tag i j)

theorem labels_injective {t u : Fin 2} {i l : Levels s} {j k : Fin (2*s)}
    (h : labels s t i j = labels s u l k) : t = u ∧ i = l ∧ j = k := by
  simp only [labels,Prod.mk.injEq] at h
  have hi := congrArg (fun w => Hash.choose w (height (2*s)+1)) h.2.1
  have hj := congrArg (fun w => Hash.choose w (2*s)) h.2.2
  rw [label_exact i.isLt,label_exact l.isLt] at hi
  rw [label_exact j.isLt,label_exact k.isLt] at hj
  exact ⟨h.1,Fin.ext hi,Fin.ext hj⟩

theorem meaning (tag : Fin 2) (q : Query s) (r : Raw (2*s)) (i : Levels s) (j : Fin (2*s)) :
    language (length s) (query s tag q r i j) ↔ Buckets.asks (Compute.policy s tag q) r i j := by
  constructor
  · rintro ⟨s',h,ok⟩
    have e := length_strict.injective h
    subst s'
    change accepts s (query s tag q r i j) at ok
    simp only [accepts,query,Equiv.apply_symm_apply] at ok
    obtain ⟨t,l,k,eq,good⟩ := ok
    obtain ⟨rfl,rfl,rfl⟩ := labels_injective eq
    exact good
  intro h
  refine ⟨s,rfl,?_⟩
  change accepts s (query s tag q r i j)
  simp only [accepts,query,Equiv.apply_symm_apply]
  exact ⟨tag,i,j,rfl,h⟩

abbrev Heuristic (e : ℕ) := ∀ n k, Word n → Word (clock e (n+k)) → Bool

def tries (s : ℕ) := 8*s^6

def tolerance (s : ℕ) := (8*s^6)*((tries s)*8)*(2*(2*(height (2*s)+1))*(2*(2*s+1)))
def bits (e s : ℕ) := clock e (length s + tolerance s)
def coins (e s : ℕ) := (tries s)*8*(rawBits (2*s)+bits e s)

abbrev Draw (e s : ℕ) := Raw (2*s) × Word (bits e s)

def draws (e s : ℕ) : Word (coins e s) ≃ (Fin (tries s * 8) → Draw e s) :=
  (blocks _ _).trans (Equiv.piCongrRight fun _ =>
    (Hash.split _ _).trans ((rawTape _).prodCongr (Equiv.refl _)))

def propose (A : Heuristic e) (tag : Fin 2) (q : Query s) (z : Draw e s) (i : Levels s) : Witness s :=
  fun j => A (length s) (tolerance s) (query s tag q z.1 i j) z.2

def hit (A : Heuristic e) (tag : Fin 2) (q : Query s) (z : Draw e s) :=
  ∃ i, Compute.policy s tag q (propose A tag q z i)

def finder (e : ℕ) (A : Heuristic e) : Finder (coins e) := fun s tag q u =>
  let v := draws e s u
  letI := Compute.verify s tag q
  letI : DecidablePred fun i => hit A tag q (v i) := fun _ => by unfold hit; infer_instance
  Scan.pick (fun i => hit A tag q (v i)) (fun i =>
    Scan.pick (fun j => Compute.policy s tag q (propose A tag q (v i) j)) (propose A tag q (v i)))

#print axioms meaning
end Adjacent.Reverse
