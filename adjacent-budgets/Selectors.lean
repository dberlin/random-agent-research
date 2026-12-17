module
public import AdjacentBudgets
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Adjacent
open Finset
open scoped Classical
noncomputable section

variable {n r m p g a : ℕ}

def scan {ι : Type} [Fintype ι] [LinearOrder ι] [Inhabited ι] (P : ι → Prop) : ι :=
  if h : (univ.filter P).Nonempty then (univ.filter P).min' h else default

theorem scan_spec {ι : Type} [Fintype ι] [LinearOrder ι] [Inhabited ι]
    {P : ι → Prop} (h : ∃ i, P i) : P (scan P) := by
  have t : (univ.filter P).Nonempty := by simpa [Finset.Nonempty] using h
  rw [scan, dite_eq_left t]
  exact (mem_filter.mp (min'_mem _ t)).2

/-- Only the test on the actual displayed word needs to be evaluated. -/
def checkRow (V : Test n) (x : Row n r) :=
  (∀ i, ∃ b, Has x i b) ∧
  ((∃ i, Has x i false ∧ Has x i true) ∨ V (fun i => decide (Has x i true)) (challenge x))

theorem checkRow_iff (V : Test n) (x : Row n r) : checkRow V x ↔ Good V x := by
  constructor
  · rintro ⟨h,⟨i,h₀,h₁⟩|ok⟩
    · exact doubled h i h₀ h₁
    refine ⟨h,fun w hw => ?_⟩
    have eq : (fun i => decide (Has x i true)) = w := by
      funext i
      by_cases ht : Has x i true
      · simp [ht, ← hw i true ht]
      obtain ⟨b,hb⟩ := h i
      cases b
      · simp [ht, ← hw i false hb]
      · contradiction
    rw [← eq]; exact ok
  · rintro ⟨h,hw⟩
    refine ⟨h, or_iff_not_imp_left.mpr fun hd => hw _ ?_⟩
    intro i b hb
    cases b
    · have ht : ¬Has x i true := fun h' => hd ⟨i,hb,h'⟩
      simp [ht]
    · simp [hb]

/-- Decode bits directly from the support; no test, challenge or external witness
is needed to read the word. -/
def decode (u : Finset (Slot n r)) : Word n := fun i => decide (∃ j, lit i true j ∈ u)

theorem decode_spec {V : Test n} {x : Row n r} {u : Finset (Slot n r)}
    (h : Keeps V x u) (hs : u.card ≤ n) : ∀ z, V (decode u) z := by
  choose d hd using mandatory h
  let f : Fin n → Slot n r := fun i => (i, some (d i))
  have sub : univ.image f ⊆ u := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact (hd i).1
  have len : (univ.image f).card = n := by
    rw [card_image_of_injective _ (show Function.Injective f from fun _ _ e => congrArg Prod.fst e)]
    simp
  have eq := eq_of_subset_of_card_le sub (hs.trans len.ge)
  have unique : ∀ i b j, lit i b j ∈ u → b = (d i).1 := by
    intro i b j hj
    rw [← eq] at hj
    obtain ⟨k,_,e⟩ := mem_image.mp hj
    have ek : k = i := congrArg Prod.fst e
    subst k
    exact (congrArg Prod.fst (Option.some.inj (congrArg Prod.snd e))).symm
  obtain ⟨w,hw,ok⟩ := (read_mask h).2 hs
  have same : decode u = w := by
    funext i
    obtain ⟨j,hj⟩ := hw i
    by_cases ht : ∃ k, lit i true k ∈ u
    · obtain ⟨k,hk⟩ := ht
      have he := (unique i true k hk).trans (unique i _ j hj).symm
      simp [decode,show ∃ k, lit i true k ∈ u from ⟨k,hk⟩,← he]
    · have he : w i = false := Bool.eq_false_iff.mpr (fun e => ht ⟨j,e ▸ hj⟩)
      simp [decode,ht,he]
  rw [same]; exact ok

def readIndex (s : Mask p g a m n r) (d : ℕ) : Fin (m+1) :=
  scan (fun j => (d ≠ 0 ∨ j ≠ 0) ∧ (s.rows j).card ≤ n)

variable (V : Family p m n) (x : Input p g a m n r)

theorem read_selector [NeZero n] (s : Mask p g a m n r)
    (hx : Regular x) (hc : Cert V x s) (d : ℕ) (hd : d ≤ 1)
    (bound : cost s ≤ budget p a m n + d) :
    (d = 0 → readIndex s d ≠ 0) ∧
    ∀ z, V x.data (readIndex s d) (decode (s.rows (readIndex s d))) z := by
  obtain ⟨base,keeps⟩ := necessary V x s hx hc
  let t : Fin (m+1) → ℕ := fun j => if j = 0 then 1-d else 0
  have st : ∑ j, t j = 1-d := by rw [sum_eq_single 0] <;> simp_all [t]
  have hsum : ∑ j, ((s.rows j).card + t j) < ∑ _ : Fin (m+1), (n+1) := by
    rw [sum_add_distrib, st, sum_const_nat (m := n+1) (fun _ _ => rfl), card_univ,
      Fintype.card_fin, Nat.mul_add, Nat.mul_one]
    unfold budget at bound
    omega
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt hsum
  have lo := (read_mask (keeps j)).1
  have ok : ∃ i, (d ≠ 0 ∨ i ≠ 0) ∧ (s.rows i).card ≤ n := by
    refine ⟨j, or_iff_not_imp_left.mpr fun e ej => ?_, by omega⟩
    subst j; simp [t] at hj; omega
  have hit : (d ≠ 0 ∨ readIndex s d ≠ 0) ∧ (s.rows (readIndex s d)).card ≤ n := scan_spec ok
  exact ⟨fun e => hit.1.resolve_left (not_not.mpr e), decode_spec (keeps _) hit.2⟩

variable [NeZero g] [NeZero a] [NeZero n] [NeZero r]

def oneLit (row : Row n r) (i : Fin n) (b : Bool) :=
  lit i b (scan (fun j => row (lit i b j)))

def wordMask (row : Row n r) (w : Word n) (skip : Prop) :=
  let t := univ.image (fun i => oneLit row i (w i))
  if skip then insert (oneLit row 0 (!(w 0))) t else t

theorem wordMask_spec {row : Row n r} (h : Full row) (v : Test n) (w : Word n)
    (skip : Prop) (good : ¬skip → ∀ z, v w z) :
    Keeps v row (wordMask row w skip) ∧ (wordMask row w skip).card ≤ n + if skip then 1 else 0 := by
  let t := univ.image (fun i => oneLit row i (w i))
  have ht : t.card ≤ n := card_image_le.trans (by simp)
  constructor
  · intro y hy
    have present : ∀ i b, oneLit row i b ∈ wordMask row w skip → Has y i b :=
      fun i b hb => ⟨_, (hy _ hb).mp (scan_spec (h i b))⟩
    have pos : ∀ i, Has y i (w i) := by
      intro i
      apply present
      have hm : oneLit row i (w i) ∈ t := mem_image_of_mem _ (mem_univ i)
      change _ ∈ if skip then insert _ t else t
      split
      · exact mem_insert_of_mem hm
      exact hm
    have all : ∀ i, ∃ b, Has y i b := fun i => ⟨_, pos i⟩
    by_cases hs : skip
    · have both : Has y 0 (!(w 0)) := present _ _ (by simp [wordMask,hs])
      have hp := pos 0
      cases e : w 0 <;> rw [e] at hp both
      · exact doubled all 0 hp both
      · exact doubled all 0 both hp
    refine ⟨all, fun u hu => ?_⟩
    rw [← show w = u from funext fun i => hu i _ (pos i)]
    exact good hs _
  · change (if skip then insert _ t else t).card ≤ _
    by_cases hs : skip
    · rw [ite_eq_left hs, ite_eq_left hs]
      exact (card_insert_le ..).trans (Nat.add_le_add_right ht _)
    simpa [hs] using ht

def put (D : Finset (Fin (m+1))) (w : Fin (m+1) → Word n) : Mask p g a m n r :=
  ⟨univ,{scan x.gate},fun i => {scan (x.bank i)},fun j => wordMask (x.rows j) (w j) (j ∈ D)⟩

omit [NeZero a] in
theorem put_spec (hx : Regular x) (D : Finset (Fin (m+1))) (w : Fin (m+1) → Word n)
    (hw : ∀ j ∉ D, ∀ z, V x.data j (w j) z) :
    Cert V x (put x D w) ∧ cost (put x D w) ≤ p+1+a+(m+1)*n+D.card := by
  have hm := fun j => wordMask_spec (hx.2.2 j) (V x.data j) (w j) (j ∈ D) (hw j)
  constructor
  · apply cert_of_pass V x _ rfl
    intro y hy
    have e : x.data = y.data := fixed hy.1
    refine iff_of_true (regular_pass V x hx)
      ⟨⟨_,(hy.2.1 _ (mem_singleton_self _)).mp (scan_spec hx.1)⟩,
       fun _ i => ⟨_, (hy.2.2.1 i _ (mem_singleton_self _)).mp (scan_spec (hx.2.1 i))⟩,?_⟩
    rw [← e]; exact fun j => (hm j).1 _ (hy.2.2.2 j)
  · have hsum : (∑ j, (wordMask (x.rows j) (w j) (j ∈ D)).card) ≤
        ∑ j : Fin (m+1), (n + if j ∈ D then 1 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases h : j ∈ D <;> simpa [h] using (hm j).2
    rw [sum_add_distrib,sum_const_nat (m := n) (fun _ _ => rfl),card_univ,Fintype.card_fin] at hsum
    have e : (∑ j : Fin (m+1), if j ∈ D then 1 else 0) = D.card := by rw [← sum_filter]; simp
    rw [e] at hsum
    simpa [cost,put,add_assoc] using Nat.add_le_add_left hsum (p+1+a)

def bothLits (row : Row n r) := univ.image (fun u : Fin n × Bool => oneLit row u.1 u.2)
def freeze (row : Row n r) :=
  bothLits row ∪ univ.image (fun i : Fin n => ((i,none) : Slot n r))

omit [NeZero n] in
theorem freeze_spec {row : Row n r} {v : Test n} (h : Good v row) :
    Keeps v row (freeze row) ∧ (freeze row).card ≤ 3*n := by
  constructor
  · intro y hy
    have pos : ∀ i b, Has row i b → Has y i b := fun i b hb => ⟨_,
      (hy _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (i,b))))).mp (scan_spec hb)⟩
    have eq : challenge y = challenge row := by
      funext i
      have he := hy (i,none) (mem_union_right _ (mem_image_of_mem (fun k => (k,none)) (mem_univ i)))
      simp only [challenge,he]
    constructor
    · intro i; obtain ⟨b,hb⟩ := h.1 i; exact ⟨b,pos i b hb⟩
    · intro w hw; rw [eq]; exact h.2 w (fun i b hb => hw i b (pos i b hb))
  · exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans (by simp; omega))

def missing (row : Row n r) : Finset (Slot n r) :=
  let i := scan (fun i => ¬∀ b, Has row i b)
  univ.image (lit i (decide (Has row i false)))

def overrideMask : Mask p g a m n r :=
  let j := scan (fun j => ¬Full (x.rows j))
  ⟨univ,{scan x.gate},fun _ => ∅,fun l => freeze (x.rows l) ∪
    (if l = j then missing (x.rows j) else ∅)⟩

def failedBank : Mask p g a m n r :=
  let i := scan (fun i => ¬∃ k, x.bank i k)
  ⟨univ,∅,fun t => if t = i then univ else ∅,fun j => bothLits (x.rows j)⟩

def failedRow : Mask p g a m n r :=
  let j := scan (fun j => ¬checkRow (V x.data j) (x.rows j))
  ⟨univ,∅,fun _ => ∅,fun i => if i = j then univ else ∅⟩

/-- All scans, including the exceptional branches, range over physical fields.
The row predicate does not quantify over words. -/
def writeMask (D : Finset (Fin (m+1))) (w : Fin (m+1) → Word n) : Mask p g a m n r :=
  if ¬Enabled x then ⟨univ,univ,fun _ => ∅,fun _ => ∅⟩
  else if ¬∀ j, checkRow (V x.data j) (x.rows j) then failedRow V x
  else if ¬Wide x then overrideMask x
  else if ¬Funded x then failedBank x
  else put x D w

private theorem oneCost {ι κ : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (t : Finset κ) : (∑ i : ι, (if i = j then t else ∅).card) = t.card := by
  rw [sum_eq_single j] <;> simp_all

theorem writeMask_spec (fit : Fits g a m n r) (D : Finset (Fin (m+1)))
    (w : Fin (m+1) → Word n) (d : ℕ) (hd : 1 + D.card ≤ m + d)
    (hw : Regular x → ∀ j ∉ D, ∀ z, V x.data j (w j) z) :
    Cert V x (writeMask V x D w) ∧ cost (writeMask V x D w) ≤ p+g+d := by
  unfold writeMask
  split
  · rename_i en
    refine ⟨cert_of_pass V x _ rfl ?_,by simp [cost]⟩
    intro y hy
    have eg : x.gate = y.gate := fixed hy.2.1
    have ne : ¬Enabled y := fun t => en (by unfold Enabled; rw [eg]; exact t)
    simp [Pass,en,ne]
  rename_i hEn
  have en := not_not.mp hEn
  split
  · rename_i bad
    let j := scan (fun j => ¬checkRow (V x.data j) (x.rows j))
    have hj : ¬Good (V x.data j) (x.rows j) :=
      fun hg => scan_spec (not_forall.mp bad) ((checkRow_iff ..).mpr hg)
    refine ⟨cert_of_pass V x _ rfl ?_,?_⟩
    · intro y hy
      have ed : x.data = y.data := fixed hy.1
      have er : x.rows j = y.rows j := fixed (by simpa [failedRow,j] using hy.2.2.2 j)
      exact iff_of_false (fun h => hj (h.2.2 j)) (fun h => hj (by rw [ed,er]; exact h.2.2 j))
    · simp only [cost,failedRow,card_univ,Fintype.card_fin,card_empty,sum_const_zero,Nat.add_zero]
      rw [oneCost]
      have h : (univ : Finset (Slot n r)).card ≤ g := by
        simpa [Slot,Fintype.card_prod,Fintype.card_option] using fit.failure
      omega
  rename_i notBad
  have good := fun j => (checkRow_iff ..).mp (not_not.mp notBad j)
  split
  · rename_i wide
    let j := scan (fun j => ¬Full (x.rows j))
    have hj : ¬Full (x.rows j) := scan_spec (not_forall.mp wide)
    let i := scan (fun i => ¬∀ b, Has (x.rows j) i b)
    have hi : ¬∀ b, Has (x.rows j) i b := scan_spec (not_forall.mp hj)
    let b := decide (Has (x.rows j) i false)
    have hb : ¬Has (x.rows j) i b := by
      by_cases h : Has (x.rows j) i false
      · have hn : ¬Has (x.rows j) i true := fun ht => hi (by rintro (_|_) <;> assumption)
        simpa [b,h] using hn
      simp [b,h]
    refine ⟨cert_of_pass V x _ rfl ?_,?_⟩
    · intro y hy
      have ed : x.data = y.data := fixed hy.1
      have ny : ¬Wide y := by
        intro h
        obtain ⟨l,hl⟩ := h j i b
        have hm : lit i b l ∈ (overrideMask x).rows j := mem_union_right _ (by
          rw [ite_eq_left (show j = j from rfl)]
          exact mem_image_of_mem (lit i b) (mem_univ l))
        exact hb ⟨l,(hy.2.2.2 j _ hm).mpr hl⟩
      refine iff_of_true ⟨en,fun h => (wide h).elim,good⟩
        ⟨⟨_,(hy.2.1 _ (mem_singleton_self _)).mp (scan_spec en)⟩,fun h => (ny h).elim,?_⟩
      rw [← ed]
      exact fun l => (freeze_spec (good l)).1 _ (fun c hc => hy.2.2.2 l c (mem_union_left _ hc))
    · have hsum := sum_le_sum (s := univ) (fun l _ => (show ((overrideMask x).rows l).card ≤ 3*n +
          (if l = j then missing (x.rows j) else ∅).card from
          (card_union_le ..).trans (Nat.add_le_add (freeze_spec (good l)).2 (le_refl _))))
      rw [sum_add_distrib,oneCost,sum_const_nat (m := 3*n) (fun _ _ => rfl),card_univ,
        Fintype.card_fin,Nat.mul_left_comm] at hsum
      have ht : (missing (x.rows j)).card ≤ r := card_image_le.trans (by simp)
      simp only [cost,overrideMask,card_univ,Fintype.card_fin,card_singleton,card_empty,sum_const_zero] at hsum ⊢
      have := fit.overrideCost
      omega
  rename_i notNarrow
  have wide := not_not.mp notNarrow
  split
  · rename_i nf
    let i := scan (fun i => ¬∃ k, x.bank i k)
    have hi : ¬∃ k, x.bank i k := scan_spec (not_forall.mp nf)
    refine ⟨cert_of_pass V x _ rfl ?_,?_⟩
    · intro y hy
      have ew : Wide y := fun j l b => ⟨_,
        (hy.2.2.2 j _ (mem_image_of_mem _ (mem_univ (l,b)))).mp (scan_spec (wide j l b))⟩
      have eb : x.bank i = y.bank i := fixed (by simpa [failedBank,i] using hy.2.2.1 i)
      exact iff_of_false (fun h => nf (h.2.1 wide)) (fun h => hi (by rw [eb]; exact h.2.1 ew i))
    · have hsum := sum_le_sum (s := univ) (fun j _ => (show (bothLits (x.rows j)).card ≤ n*2 from
        card_image_le.trans (by simp)))
      rw [sum_const_nat (m := n*2) (fun _ _ => rfl),card_univ,Fintype.card_fin,
        ← Nat.mul_assoc,Nat.mul_comm _ 2] at hsum
      unfold cost failedBank
      rw [oneCost]
      simp only [card_univ,Fintype.card_fin,card_empty]
      have := fit.bank
      omega
  rename_i nF
  have reg : Regular x := ⟨en,not_not.mp nF,wide⟩
  obtain ⟨cert,bound⟩ := put_spec V x reg D w (hw reg)
  have := fit.size
  exact ⟨cert,by omega⟩

def bypassSelector := writeMask V x univ (fun _ _ => false)

theorem deterministic_bypass (fit : Fits g a m n r) :
    Cert V x (bypassSelector V x) ∧ cost (bypassSelector V x) ≤ p+g+2 := by
  apply writeMask_spec V x fit
  · simp; omega
  · intro _ j hj; exact (hj (mem_univ j)).elim

#print axioms deterministic_bypass
#print axioms read_selector
end
end Adjacent
