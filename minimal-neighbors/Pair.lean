module

public import Resolution

@[expose] public section

namespace Neighbors
open Var

/-- A finite indexed family split into two sides. Indices count occurrences. -/
structure Input where
  idx : Finset ℕ
  side : ℕ → Bool
  row : ℕ → Clause
  rawOnly : ∀ i ∈ idx, ∀ l ∈ row i, ∃ j, l.1 = raw j
  clean : ∀ i ∈ idx, ∀ l ∈ row i, flip l ∉ row i
  unsat : ∀ b (a : State), ∃ i ∈ idx, side i = b ∧ ¬ Holds a (row i)

namespace Input
variable (F : Input)

def indices (b : Bool) := F.idx.filter (fun i => F.side i = b)
def source (b : Bool) := (F.indices b).image F.row
def D (i : ℕ) := insert (arm (F.side i), false) (F.row i)
def A (i : ℕ) := insert (mark i, true) (F.D i)
def test (i : ℕ) (l : Lit) : Clause := {(mode,false), (mark i,true), flip l}
def link (i : ℕ) : Clause := {(mark i,false), (mode,true)}
def tailC : Clause := insert (mode,false) (F.idx.image fun i => (mark i,false))
def special (b : Bool) : Clause := insert (arm b,true) (F.idx.image fun i => (mark i,true))
def common : Pool := insert F.tailC ((F.idx.image F.A ∪ F.idx.image link) ∪
    F.idx.biUnion fun i => (F.D i).image (test i))
def out (b : Bool) := insert (F.special b) F.common

theorem mem {C : Clause} : C ∈ F.common ↔ C = F.tailC ∨ (∃ i ∈ F.idx, F.A i = C) ∨
    (∃ i ∈ F.idx, link i = C) ∨ ∃ i ∈ F.idx, ∃ l ∈ F.D i, test i l = C := by
  simp only [common, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, or_assoc]

@[simp] theorem special_sat (a : State) (b : Bool) : Holds a (F.special b) ↔
    a (arm b) = true ∨ ∃ i ∈ F.idx, a (mark i) = true := by
  simp [Holds, special]

@[simp] theorem tail_sat (a : State) : Holds a F.tailC ↔
    a mode = false ∨ ∃ i ∈ F.idx, a (mark i) = false := by
  simp [Holds, tailC]

@[simp] theorem A_sat (a : State) (i : ℕ) : Holds a (F.A i) ↔
    a (mark i) = true ∨ Holds a (F.D i) := by simp [Holds,A]

@[simp] theorem D_sat (a : State) (i : ℕ) : Holds a (F.D i) ↔
    a (arm (F.side i)) = false ∨ Holds a (F.row i) := by simp [Holds,D]

@[simp] theorem link_sat (a : State) (i : ℕ) : Holds a (link i) ↔
    a (mark i) = false ∨ a mode = true := by simp [Holds,link]

@[simp] theorem test_sat (a : State) (i : ℕ) (l : Lit) : Holds a (test i l) ↔
    a mode = false ∨ a (mark i) = true ∨ a l.1 ≠ l.2 := by
  simp [Holds,test,flip,Bool.eq_not_iff]

theorem other (i : ℕ) : ∃ j ∈ F.idx, j ≠ i := by
  obtain ⟨j,hj,h,_⟩ := F.unsat (!F.side i) (fun _ => false)
  exact ⟨j,hj,by rintro rfl; simp at h⟩

theorem raw_or_arm {i : ℕ} (hi : i ∈ F.idx) {l : Lit} (hl : l ∈ F.D i) :
    l = (arm (F.side i),false) ∨ ∃ j, l.1 = raw j := by
  rcases Finset.mem_insert.mp hl with h|h
  · exact .inl h
  · exact .inr (F.rawOnly i hi l h)

theorem consistent {i : ℕ} (hi : i ∈ F.idx) {l k : Lit}
    (hl : l ∈ F.D i) (hk : k ∈ F.D i) (e : l.1 = k.1) : l = k := by
  rcases Finset.mem_insert.mp hl with rfl|h <;> rcases Finset.mem_insert.mp hk with rfl|g
  · rfl
  · obtain ⟨j,hj⟩ := F.rawOnly i hi k g; simp [hj] at e
  · obtain ⟨j,hj⟩ := F.rawOnly i hi l h; simp [hj] at e
  · by_contra hn
    have ne : l.2 ≠ k.2 := fun eq => hn (Prod.ext e eq)
    have he : flip l = k := Prod.ext e (by change (!l.2) = k.2; cases h1 : l.2 <;> cases h2 : k.2 <;> simp_all)
    exact F.clean i hi l h (he.symm ▸ g)

theorem inconsistent (b : Bool) : ¬ ∃ a, Models a (F.out b) := by
  rintro ⟨a,ha⟩
  have h : Models a F.common := fun _ hc => ha _ (Finset.mem_insert_of_mem hc)
  have hz : a mode = false := by
    by_contra hz
    obtain ⟨i,hi,hv⟩ := ((F.tail_sat a).mp (h _ (by simp [common]))).resolve_left hz
    have hd := (F.A_sat a i).mp (h _ (F.mem.mpr (.inr (.inl ⟨i,hi,rfl⟩))))
    obtain ⟨l,hl,he⟩ := hd.resolve_left (by simp [hv])
    have ht := h _ (F.mem.mpr (.inr (.inr (.inr ⟨i,hi,l,hl,rfl⟩))))
    simp [hz,hv,he] at ht
  have hv (i) (hi : i ∈ F.idx) : a (mark i) = false := by
    have hl := h _ (F.mem.mpr (.inr (.inr (.inl ⟨i,hi,rfl⟩))))
    simpa [hz] using hl
  have hb := (F.special_sat a b).mp (ha _ (by simp [out]))
  obtain ⟨i,hi,hs,hn⟩ := F.unsat b a
  have hq := h _ (F.mem.mpr (.inr (.inl ⟨i,hi,rfl⟩)))
  rcases hb with hb | ⟨j,hj,hj'⟩
  · simp [hv i hi,hs,hb,hn] at hq
  · simp [hv j hj] at hj'

/-- Select just one row for a deletion test, prescribing the original variables freely. -/
def focus (i : ℕ) (a : State) : State
  | mode => true
  | mark j => decide (j ≠ i)
  | v => a v

theorem focus_val {i : ℕ} (hi : i ∈ F.idx) (a : State) {l : Lit} (hl : l ∈ F.D i) :
    focus i a l.1 = a l.1 := by
  rcases F.raw_or_arm hi hl with rfl | ⟨j,h⟩
  · rfl
  · rw [h]; rfl

theorem focus_ok (b : Bool) {i : ℕ} (hi : i ∈ F.idx) (a : State) (C : Clause)
    (ha : F.A i ≠ C → Holds (focus i a) (F.D i))
    (ht : ∀ l ∈ F.D i, test i l ≠ C → a l.1 ≠ l.2) :
    Models (focus i a) ((F.out b).erase C) := by
  intro K hk
  obtain ⟨ne,hk⟩ := Finset.mem_erase.mp hk
  rcases Finset.mem_insert.mp hk with rfl|h
  · obtain ⟨j,hj,hne⟩ := F.other i
    exact (F.special_sat _ _).mpr (.inr ⟨j,hj,by simp [focus,hne]⟩)
  rcases F.mem.mp h with rfl|⟨j,_,rfl⟩|⟨j,_,rfl⟩|⟨j,_,l,hl,rfl⟩
  · exact (F.tail_sat _).mpr (.inr ⟨i,hi,by simp [focus]⟩)
  · by_cases e : j = i
    · subst j; exact (F.A_sat _ _).mpr (.inr (ha ne))
    · exact (F.A_sat _ _).mpr (.inl (by simp [focus,e]))
  · exact (link_sat _ _).mpr (.inr rfl)
  · by_cases e : j = i
    · subst j; exact (test_sat _ _ _).mpr (.inr (.inr (by rw [F.focus_val hi a hl]; exact ht l hl ne)))
    · exact (test_sat _ _ _).mpr (.inr (.inl (by simp [focus,e])))

def off (C : Clause) (v : Var) := decide ((v,false) ∈ C)

theorem off_val {i : ℕ} (hi : i ∈ F.idx) {l : Lit} (hl : l ∈ F.D i) :
    off (F.D i) l.1 ≠ l.2 := by
  rintro eq
  cases h : l.2 with
  | false =>
    have hm : (l.1,false) ∈ F.D i := by rw [← h]; exact hl
    simp [off,hm,h] at eq
  | true =>
    have hm : (l.1,false) ∉ F.D i := by
      intro hn
      have := congrArg Prod.snd (F.consistent hi hl hn rfl)
      simp [h] at this
    simp [off,hm,h] at eq

theorem minimal (b : Bool) : Minimal (F.out b) := by
  refine ⟨F.inconsistent b, ?_⟩
  intro C h
  rcases Finset.mem_insert.mp h with rfl | h
  · refine ⟨fun _ => false, ?_⟩
    intro K hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    rcases Finset.mem_insert.mp hk with e|hh
    · exact (hne e).elim
    rcases F.mem.mp hh with rfl|⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,l,_,rfl⟩ <;> simp
  rcases F.mem.mp h with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,l,hl,rfl⟩
  · refine ⟨fun _ => true, ?_⟩
    intro K hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    rcases Finset.mem_insert.mp hk with rfl|hh
    · simp
    rcases F.mem.mp hh with rfl|⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,l,_,rfl⟩ <;> simp_all
  · exact ⟨_, F.focus_ok b hi (off (F.D i)) _ (fun ne => (ne rfl).elim)
      (fun _ hl _ => F.off_val hi hl)⟩
  · let a : State := fun v => decide (v = mark i)
    refine ⟨a, ?_⟩
    intro K hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    rcases Finset.mem_insert.mp hk with rfl|hh
    · exact (F.special_sat _ _).mpr (.inr ⟨i,hi,by simp [a]⟩)
    rcases F.mem.mp hh with rfl|⟨j,_,rfl⟩|⟨j,_,rfl⟩|⟨j,_,l,_,rfl⟩
    · simp [a]
    · simp [a]
    · have : j ≠ i := fun e => hne (by rw [e])
      simp [a,this]
    · simp [a]
  · let a : State := fun v => if v = l.1 then l.2 else off (F.D i) v
    apply Exists.intro (focus i a)
    apply F.focus_ok b hi a
    · exact fun _ => ⟨l,hl,by rw [F.focus_val hi a hl]; simp [a]⟩
    · intro k hk hne
      have diff : k.1 ≠ l.1 := fun e => hne (by rw [F.consistent hi hk hl e])
      simpa [a,diff] using F.off_val hi hk

/-- An edit can first be observed at exactly the cheaper input violation budget. -/
def distinguish (k : ℕ) := ∃ U : Pool, U ⊆ F.common ∧ U.card ≤ k ∧
    ∃ a, Models a (F.common \ U) ∧ Holds a (F.special true) ≠ Holds a (F.special false)

def violatesAtMost (k : ℕ) := ∃ (b : Bool) (a : State) (J : Finset ℕ), J ⊆ F.indices b ∧ J.card ≤ k ∧
    ∀ i ∈ F.indices b, i ∉ J → Holds a (F.row i)

theorem A_inj : Set.InjOn F.A ↑F.idx := by
  intro i hi j hj e
  have h : (mark i,true) ∈ F.A j := e ▸ (by simp [A] : (mark i,true) ∈ F.A i)
  rcases Finset.mem_insert.mp h with h|h
  · simpa using h
  · rcases F.raw_or_arm hj h with h|⟨u,h⟩ <;> simp at h

theorem distance (k : ℕ) : F.distinguish k ↔ F.violatesAtMost k := by
  constructor
  · rintro ⟨U,_,hu,a,ha,hd⟩
    simp only [special_sat] at hd
    have clear (i) (hi : i ∈ F.idx) : a (mark i) = false := by
      by_contra hn
      have hm : ∃ j ∈ F.idx, a (mark j) = true := ⟨i,hi,by simpa using hn⟩
      simp [hm] at hd
    have someArm : ∃ b, a (arm b) = true := by
      by_contra hn; push Not at hn
      simp [hn] at hd
    obtain ⟨b,hb⟩ := someArm
    let J := (F.indices b).filter fun i => F.A i ∈ U
    have sub : J ⊆ F.indices b := Finset.filter_subset _ _
    refine ⟨b,a,J,sub,?_,?_⟩
    · have inj : Set.InjOn F.A ↑J := F.A_inj.mono (show ↑J ⊆ (↑F.idx : Set ℕ) from
        fun _ hi => (Finset.mem_filter.mp (sub hi)).1)
      rw [← Finset.card_image_of_injOn inj]
      apply le_trans _ hu
      apply Finset.card_le_card
      intro c hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hi).2
    · intro i hi hn
      obtain ⟨hi',hs⟩ := Finset.mem_filter.mp hi
      have hh := ha (F.A i) (Finset.mem_sdiff.mpr ⟨F.mem.mpr (.inr (.inl ⟨i,hi',rfl⟩)),
        fun he => hn (Finset.mem_filter.mpr ⟨hi,he⟩)⟩)
      simpa [clear i hi',hs,hb] using hh
  · rintro ⟨b,a,J,hj,hk,h⟩
    let d : State := fun v => match v with
      | raw j => a (raw j)
      | arm c => decide (c = b)
      | _ => false
    refine ⟨J.image F.A,?_,le_trans Finset.card_image_le hk,d,?_,?_⟩
    · intro c hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      exact F.mem.mpr (.inr (.inl ⟨i,(Finset.mem_filter.mp (hj hi)).1,rfl⟩))
    · intro c hc
      obtain ⟨hc,he⟩ := Finset.mem_sdiff.mp hc
      rcases F.mem.mp hc with rfl|⟨i,hi,rfl⟩|⟨i,_,rfl⟩|⟨i,_,l,_,rfl⟩
      · simp [d]
      · by_cases e : F.side i = b
        · obtain ⟨l,hl,ht⟩ := h i (Finset.mem_filter.mpr ⟨hi,e⟩)
            (fun hh => he (Finset.mem_image_of_mem _ hh))
          obtain ⟨j,hj'⟩ := F.rawOnly i hi l hl
          have hit : d l.1 = l.2 := by rw [hj'] at ht ⊢; exact ht
          exact (F.A_sat d i).mpr (.inr ((F.D_sat d i).mpr (.inr ⟨l,hl,hit⟩)))
        · simp [d,e]
      · simp [d]
      · simp [d]
    · cases b <;> simp [d]

end Input
end Neighbors
