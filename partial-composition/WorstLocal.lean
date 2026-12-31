module

public import WorstLayout

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open LocalRead Signal ParityPrice RecoveryBound Finset
open scoped Classical
variable {N : ℕ} {X : Board N} {l : List ℕ}

def amount (X : Board N) (l : List ℕ) : ℕ :=
  if r : Room N l then (line X {targetIndex r}).card else 0

lemma amount_eq (X : Board N) (r : Room N l) : amount X l = (line X {targetIndex r}).card :=
  dite_eq_left r

lemma limits (h : Separated X) (r : Room N l) :
    38*groups N ≤ 100*amount X l ∧ 100*amount X l ≤ 40*groups N := by
  rw [amount_eq X r]
  exact ⟨h.lower _,h.upper _⟩

lemma escape (h : Separated X) (r : Room N l) {J : Finset (Group N)}
    (small : 100*J.card < 42*groups N) (free : ¬ line X {targetIndex r} ⊆ J) :
    ∃ a z, raw X z = encode N (diff N l true false a) ∧ ∀ j ∈ J, z j = false := by
  by_cases ex : ∃ i, line X {i} ⊆ J
  · obtain ⟨i,hi⟩ := ex
    have ne : i ≠ targetIndex r := by rintro rfl; exact free hi
    obtain ⟨a,zero⟩ := clear_other r i ne
    exact ⟨a,pinned h small _ (fun u hu => by rw [only_one h J small hu hi,zero])⟩
  exact ⟨0,pinned h small _ (fun i hi => (ex ⟨i,hi⟩).elim)⟩

lemma signal_equal {i : Fin (labels N)} {a b : Group N → Bool}
    (eq : ∀ j ∈ line X {i}, a j = b j) : raw X a i = raw X b i := by
  have u : -sgn (raw X a i) = -sgn (raw X b i) := by
    rw [raw_sign,raw_sign]
    apply prod_congr rfl
    intro j _
    cases e : X j i
    · rw [eq j ((line_single X i j).mpr e)]
    simp [sgn]
  cases p : raw X a i <;> cases q : raw X b i <;> first | rfl | norm_num [p,q,sgn] at u

/-- Physical local experiment with group zero and slot zero. Both signal
    values and all within-half choices and compatible patterns are allowed. -/
def Stops (X : Board N) (l : List ℕ) (J : Finset (Group N)) : Prop :=
  ∀ b c a d u w, raw X u = encode N (diff N l b false a) →
    raw X w = encode N (diff N l c false d) → (∀ j ∈ J, u j = w j) → b = c

theorem exact_local (h : Separated X) (r : Room N l) :
    IsLeast {a | ∃ J : Finset (Group N), J.card = a ∧ Stops X l J} (amount X l) := by
  constructor
  · refine ⟨line X {targetIndex r},(amount_eq X r).symm,?_⟩
    intro b c a d u w e f g
    have q := signal_equal (X:=X) (i:=targetIndex r) (a:=u) (b:=w) g
    rwa [e,f,diff_signal r,diff_signal r] at q
  rintro _ ⟨J,rfl,stop⟩
  by_contra! bad
  have u := (limits h r).2
  have free : ¬line X {targetIndex r} ⊆ J := by
    intro he
    exact bad.not_ge ((amount_eq X r).le.trans (card_le_card he))
  obtain ⟨a,z,hz,same⟩ := escape h r (J:=J) (by omega) free
  apply (by decide : true ≠ false)
  refine stop true false a 0 z (fun _ => false) hz ?_ same
  funext i
  rw [raw_zero,diff_zero,encode_bit _ (by positivity)]
  simp

end PartialComposition.Secret.Linear.Worst
