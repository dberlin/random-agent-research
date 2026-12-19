module

public import Gates

@[expose] public section
noncomputable section
open Neighbors Neighbors.Var Classical
namespace Wire

def negGate (h : Bool) (e : Bool) : Clause := {(arm h,e),(w,e)}
def inverter (h : Bool) : Pool := {negGate h true,negGate h false}

theorem not_iff (v : State) (h) : Models v (inverter h) ↔ v w = !v (arm h) := by
  simp only [inverter,Models,Finset.mem_insert,Finset.mem_singleton,or_imp,forall_and,
    forall_eq,negGate,ins,unit,On]
  cases v w <;> cases v (arm h) <;> simp

namespace Base
variable (F : Base)
def code (C : Clause) : ℕ := if h : C ∈ F.core then (F.core.equivFin ⟨C,h⟩).val else 0

theorem distinct {K C : Clause} (hk : K ∈ F.core) (hc : C ∈ F.core) (e : F.code K = F.code C) : K = C := by
  simp only [code,dite_eq_left hk,dite_eq_left hc] at e
  exact congrArg Subtype.val (F.core.equivFin.injective (Fin.ext e))

def flag (C : Clause) : Lit := (sel (F.code C),true)
def flags : Clause := F.core.image F.flag
def lock := insert (t,false) F.flags
def test (C : Clause) (l : Lit) : Clause := {Neighbors.flip (F.flag C),Neighbors.flip l}
def tests := F.core.biUnion fun C => C.image (F.test C)
def body := F.core ∪ F.tests

def forward : Clause := {(t,true),(a,true),(w,false)}
def back : Clause := {(t,true),(a,false),(w,true)}
def pinX (j : ℕ) : Clause := insert (raw j,false) back
def dataBits : Clause := F.X.image fun j => (raw j,true)
def challenge := F.dataBits ∪ back
def checks := insert F.lock (insert forward (insert F.challenge (F.X.image pinX)))
def circuit (h : Bool) := F.core ∪ inverter h
def full (h : Bool) := F.body ∪ (inverter h ∪ F.checks)

theorem wires (x : State) (u d : Bool) (s : ℕ → Bool) (h : Bool) :
    Models (state x u u (!u) d (F.values x u) s) (F.circuit h) := by
  rw [circuit,union,not_iff]
  exact ⟨F.honest _ _ _ _ _, by cases h <;> rfl⟩

theorem functions (v) (h : Bool) : Models v (F.circuit h) ↔
    Models v F.core ∧ v w = !v a := by
  rw [circuit,union,not_iff]
  cases h
  · rfl
  · exact and_congr_right fun hc => by rw [show arm true = b from rfl,F.equal v hc]

theorem stable (v : State) (z d : Bool) (s : ℕ → Bool) {C : Clause} (hc : C ∈ F.core)
    {l : Lit} (hl : l ∈ C) :
    On (state v (v a) (v b) z d (fun i => v (q i)) s) l ↔ On v l := by
  let u := state v (v a) (v b) z d (fun i => v (q i)) s
  have step {o : Lit} {D : Clause} (hg : C ∈ Gate o D) (ho : u o.1 = v o.1)
      (hd : ∀ k ∈ D, u k.1 = v k.1) : u l.1 = v l.1 := by
    rcases Finset.mem_insert.mp hg with rfl|hg
    · rcases Finset.mem_insert.mp hl with rfl|hl
      · exact ho
      · exact hd _ hl
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact ho
      · exact hd k hk
  suffices e : u l.1 = v l.1 from by change u l.1 = l.2 ↔ _; rw [e]; rfl
  rcases Finset.mem_union.mp hc with hg|hg
  · apply step hg rfl
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact atQ _ _ _ _ _ _ _ _
  · obtain ⟨i,hi,hg⟩ := Finset.mem_biUnion.mp hg
    apply step hg (atQ _ _ _ _ _ _ _ _)
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rfl
    · obtain ⟨j,_,e⟩ := F.data i hi k hk
      rw [e]; rfl

theorem quiet (v) (hv : Models v F.body) (C) (hc : C ∈ F.core) : v (sel (F.code C)) = false := by
  obtain ⟨h1,h2⟩ := (union _ _ _).mp hv
  obtain ⟨l,hl,e⟩ := h1 C hc
  have := h2 (F.test C l) (Finset.mem_biUnion.mpr ⟨C,hc,Finset.mem_image_of_mem _ hl⟩)
  simp only [test,ins,unit,inv] at this
  simpa [flag,On] using this.resolve_right (not_not.mpr e)

theorem locked (v) (hv : Models v F.body) (hl : Holds v F.lock) : v t = false := by
  rcases (ins _ _ _).mp hl with he|⟨l,hl,e⟩
  · exact he
  · obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    simp [flag,F.quiet v hv C hc] at e

theorem good (x : State) (u z d : Bool) :
    Models (state x u u z d (F.values x u) (fun _ => false)) F.body := by
  rw [body,union]
  refine ⟨F.honest _ _ _ _ _,?_⟩
  intro K hk
  obtain ⟨C,_,h⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
  simp [test,flag,On,Neighbors.flip]

/-- A selected row disables the external comparison, never a gate definition. -/
theorem diagnostic (h : Bool) (C) (hc : C ∈ F.core) (K : Clause)
    (r : Lit → Prop) (hr : ∀ l k, r l → r k → l = k)
    (ha : K ≠ C → ∃ l ∈ C, r l) (hb : ∀ l ∈ C, r l → F.test C l = K) :
    ∃ v, Models v ((F.full h).erase K) := by
  obtain ⟨v,hv,hp⟩ := F.probe C hc r hr
  let u := state v (v a) (v b) (!v (arm h)) true (fun i => v (q i)) (fun j => decide (j = F.code C))
  have st {J} (hj : J ∈ F.core) {l} (hl : l ∈ J) : On u l ↔ On v l := F.stable _ _ _ _ hj hl
  have hi : Models u (inverter h) := (not_iff _ _).mpr (by cases h <;> rfl)
  have hx : Models u F.checks := by
    rw [checks,add,add,add]
    refine ⟨(ins _ _ _).mpr (.inr ⟨F.flag C,Finset.mem_image_of_mem _ hc,by simp [u,flag]⟩),
      (ins _ _ _).mpr (.inl rfl),⟨(t,true),by simp [challenge,back],rfl⟩,?_⟩
    intro J hj
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(t,true),by simp [pinX,back],rfl⟩
  refine ⟨u,?_⟩
  intro J hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  rcases Finset.mem_union.mp hj with g|g
  · rcases Finset.mem_union.mp g with hj|hj
    · by_cases e : J = C
      · subst J
        obtain ⟨l,hl,he⟩ := ha (Ne.symm ne)
        exact ⟨l,hl,(st hc hl).mpr ((hp l hl).mpr he)⟩
      · obtain ⟨l,hl,he⟩ := hv J hj e
        exact ⟨l,hl,(st hj hl).mpr he⟩
    · obtain ⟨A,hA,hj⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
      simp only [test,ins,unit,inv]
      by_cases eq : F.code A = F.code C
      · have e := F.distinct hA hc eq
        subst A
        exact .inr fun he => ne (hb l hl ((hp l hl).mp ((st hc hl).mp he)))
      · left; simp [On,flag,u,eq]
  · exact ((union _ _ _).mpr ⟨hi,hx⟩) J g

theorem origin (h : Bool) :
    (∃ v, Models v ((F.full h).erase F.challenge)) ∧
    (∀ v, Models v ((F.full h).erase F.challenge) →
      v a = true ∧ v b = true ∧ v w = false ∧ v t = false ∧
      (∀ i ∈ F.I, v (q i) = true) ∧ (∀ j ∈ F.X, v (raw j) = false) ∧
      (∀ C ∈ F.core, v (sel (F.code C)) = false)) := by
  constructor
  · let x : State := fun _ => false
    let v := state x true true false false (F.values x true) (fun _ => false)
    have hi : Models v (inverter h) := (not_iff _ _).mpr (by cases h <;> rfl)
    refine ⟨v,?_⟩
    intro K hk
    obtain ⟨ne,hk⟩ := Finset.mem_erase.mp hk
    rcases Finset.mem_union.mp hk with g|g
    · exact F.good x true false false K g
    rcases Finset.mem_union.mp g with g|g
    · exact hi K g
    simp only [checks,Finset.mem_insert,Finset.mem_image] at g
    rcases g with rfl|rfl|e|⟨j,_,rfl⟩
    · exact (ins _ _ _).mpr (.inl rfl)
    · exact ⟨(a,true),by simp [forward],rfl⟩
    · exact (ne e).elim
    · exact (ins _ _ _).mpr (.inl rfl)
  · intro v hv
    have hh (K) (hk : K ∈ F.full h) (e : K ≠ F.challenge) := hv K (Finset.mem_erase.mpr ⟨e,hk⟩)
    have diff (K) (hk : K ∈ F.core) : K ≠ F.challenge := by
      intro he
      have hw : (w,true) ∈ K := by rw [he]; simp [challenge,back]
      have := F.stable (fun _ => false) true false (fun _ => false) hk hw
      simp [On,state] at this
    have bd : Models v F.body := by
      intro K hk
      apply hh K (Finset.mem_union_left _ hk)
      rcases Finset.mem_union.mp hk with g|g
      · exact diff _ g
      · obtain ⟨C,_,hj⟩ := Finset.mem_biUnion.mp g
        obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
        intro he
        have : Neighbors.flip (F.flag C) ∈ F.challenge := he ▸ (by simp [test] : Neighbors.flip (F.flag C) ∈ F.test C l)
        simp [flag,Neighbors.flip,sel,challenge,dataBits,back,a,w,t] at this
    have hi : Models v (inverter h) := by
      intro K hk
      apply hh _ (Finset.mem_union_right _ (Finset.mem_union_left _ hk))
      intro he
      have : (t,true) ∈ K := by rw [he]; simp [challenge,back]
      simp only [inverter,Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl <;> simp [negGate,t,w] at this
    have keep (K) (hk : K ∈ F.checks) := hh K (Finset.mem_union_right _ (Finset.mem_union_right _ hk))
    have ht := F.locked v bd (keep _ (by simp [checks]) (by
      intro he
      have : (t,false) ∈ F.challenge := he ▸ (by simp [lock] : (t,false) ∈ F.lock)
      simp [challenge,back,dataBits,t,a,w] at this))
    have hc := ((union _ _ _).mp bd).1
    have hw := ((F.functions v h).mp ((union _ _ _).mpr ⟨hc,hi⟩)).2
    have ha : v a = true := by
      have hf := keep forward (by simp [checks]) (by
        intro he
        have : (w,false) ∈ F.challenge := he ▸ (by simp [forward] : (w,false) ∈ forward)
        simp [challenge,back,dataBits,w,t,a] at this)
      simp [forward,On,ht,hw] at hf
      exact hf
    rw [ha] at hw
    refine ⟨ha,(F.equal v hc).trans ha,hw,ht,?_,?_,F.quiet v bd⟩
    · intro i hi
      exact ((F.low_iff v i).mp ((F.lows_iff v).mp ((union _ _ _).mp hc).2 i hi)).mpr (.inl ha)
    · intro j hj
      have hpin := keep (pinX j) (by simp [checks]; grind) (by
        intro he
        have : (raw j,false) ∈ F.challenge := he ▸ (by simp [pinX] : (raw j,false) ∈ pinX j)
        simp [challenge,back,dataBits,w,t,a] at this)
      simpa [pinX,back,On,ht,hw,ha] using hpin

theorem bits (v) : Holds v F.challenge ↔ (∃ j ∈ F.X, v (raw j) = true) ∨ Holds v back := by
  simp [challenge,dataBits,Holds,or_and_right,exists_or]

theorem minimal (h : Bool) : Minimal (F.full h) := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨ha,_,hw,ht,_,hx,_⟩ := (F.origin h).2 v (fun _ hk => hv _ (Finset.mem_erase.mp hk).2)
    have := hv F.challenge (by simp [full,checks])
    rw [bits] at this
    rcases this with ⟨j,hj,he⟩|hh
    · simp [hx j hj] at he
    · simp [back,On,ht,ha,hw] at hh
  · intro K hk
    rcases Finset.mem_union.mp hk with g|g
    · rcases Finset.mem_union.mp g with g|g
      · exact F.diagnostic h K g K (fun _ => False) (by simp) (by simp) (by simp)
      · obtain ⟨C,hc,hk⟩ := Finset.mem_biUnion.mp g
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
        exact F.diagnostic h C hc _ (fun k => k = l) (by grind) (fun _ => ⟨l,hl,rfl⟩) (by grind)
    have help (x : State) (u z d : Bool)
        (hi : ∀ e, negGate h e ≠ K → u = e ∨ z = e)
        (hl : F.lock ≠ K → d = false)
        (hf : forward ≠ K → d = true ∨ u = true ∨ z = false)
        (hp : ∀ j ∈ F.X, pinX j ≠ K → x (raw j) = false ∨ d = true ∨ u = false ∨ z = true)
        (hc : F.challenge ≠ K → (∃ j ∈ F.X, x (raw j) = true) ∨ d = true ∨ u = false ∨ z = true) :
        ∃ v, Models v ((F.full h).erase K) := by
      let v := state x u u z d (F.values x u) (fun _ => false)
      refine ⟨v,?_⟩
      intro J hj
      obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
      rcases Finset.mem_union.mp hj with H|H
      · exact F.good x u z d J H
      rcases Finset.mem_union.mp H with H|H
      · have ee (e) (he : negGate h e ≠ K) : Holds v (negGate h e) := by
          cases h <;> simpa [v,negGate,On,w,state] using hi e he
        simp only [inverter,Finset.mem_insert,Finset.mem_singleton] at H
        rcases H with rfl|rfl <;> exact ee _ ne
      simp only [checks,Finset.mem_insert,Finset.mem_image] at H
      rcases H with rfl|rfl|rfl|⟨j,hX,rfl⟩
      · exact (ins _ _ _).mpr (.inl (hl ne))
      · simpa [v,forward,On,t,a,w,state] using hf ne
      · rw [bits]; simpa [v,back,On,t,a,w,state] using hc ne
      · simpa [v,pinX,back,On,t,a,w,state] using hp j hX ne
    rcases Finset.mem_union.mp g with g|g
    · simp only [inverter,Finset.mem_insert,Finset.mem_singleton] at g
      rcases g with rfl|rfl
      · apply help (fun _ => false) false false false
        · intro e; cases e <;> simp
        all_goals simp
      · apply help (fun _ => false) true true false
        · intro e; cases e <;> simp
        all_goals simp
    simp only [checks,Finset.mem_insert,Finset.mem_image] at g
    rcases g with rfl|rfl|rfl|⟨j,hj,rfl⟩
    · apply help (fun _ => false) false true true
      · intro e; cases e <;> simp
      all_goals simp
    · apply help (fun _ => false) false true false
      · intro e; cases e <;> simp
      all_goals simp
    · exact (F.origin h).1
    · apply help (fun v => decide (v = raw j)) true false false
      · intro e; cases e <;> simp
      · simp
      · simp
      · intro i _ ne; have : i ≠ j := fun e => ne (by rw [e]); simp [this]
      · exact fun _ => .inl ⟨j,hj,by simp⟩
end Base
end Wire
