module

public import TMTerm

@[expose] public section
namespace Multi.TM
open SignedRepair

variable {X Y : Type} {m : X → ℕ} {Γ : X → Store} {f g s : X → Bits} {a b : X → ℕ}

theorem Bound.const (k : ℕ) : Bound m (fun _ => k) := ⟨_,.const k,fun _ => le_rfl⟩
theorem Bound.input (m : X → ℕ) : Bound m m := ⟨_,.arg,fun _ => le_rfl⟩

theorem Bound.add (ha : Bound m a) (hb : Bound m b) : Bound m (fun x => a x + b x) := by
  obtain ⟨_,hp,h⟩ := ha
  obtain ⟨_,hq,k⟩ := hb
  exact ⟨_,hp.add hq,fun x => Nat.add_le_add (h x) (k x)⟩

theorem Bound.mul (ha : Bound m a) (hb : Bound m b) : Bound m (fun x => a x * b x) := by
  obtain ⟨_,hp,h⟩ := ha
  obtain ⟨_,hq,k⟩ := hb
  exact ⟨_,hp.mul hq,fun x => Nat.mul_le_mul (h x) (k x)⟩

theorem Bound.mono (ha : Bound m a) (h : ∀ x, b x ≤ a x) : Bound m b := by
  obtain ⟨_,hp,k⟩ := ha
  exact ⟨_,hp,fun x => (h x).trans (k x)⟩

theorem Bound.pull (ha : Bound m a) (r : Y → X) : Bound (fun y => m (r y)) (fun y => a (r y)) := by
  obtain ⟨_,hp,k⟩ := ha
  exact ⟨_,hp,fun y => k (r y)⟩

theorem C.bound (h : C m Γ f) : Bound m (fun x => (f x).length) := h.choose_spec.2.2

theorem C.congr (h : C m Γ f) (he : ∀ x, f x = g x) : C m Γ g := funext he ▸ h

theorem C.pull (h : C m Γ f) (r : Y → X) : C (fun y => m (r y)) (fun y => Γ (r y)) (fun y => f (r y)) := by
  obtain ⟨e,he,ht,hl⟩ := h
  exact ⟨e,fun y => he (r y),ht.pull r,hl.pull r⟩

theorem C.skip (h : C m Γ f) (a : X → Bits) : C m (fun x => a x :: Γ x) f := by
  obtain ⟨e,he,ht,hl⟩ := h
  exact ⟨.skip e,fun x => he x,ht.add (.const 1),hl⟩

theorem C.up (h : C m Γ f) (s : X → Bits) (a : X → ℕ → Bits) :
    C (fun y : StepsOf s => m y.1) (frame Γ s a) (fun y => f y.1) :=
  (((h.pull (fun y : StepsOf s => y.1)).skip (fun y => unary y.2)).skip
    (fun y => (s y.1).drop y.2)).skip (fun y => a y.1 y.2)

theorem C.pick (i : ℕ) (h : ∀ x, (Γ x)[i]?.getD [] = f x) (hb : Bound m (fun x => (f x).length)) :
    C m Γ f := ⟨.pick i,h,.const 1,hb⟩

theorem C.nil : C m Γ (fun _ => []) := ⟨.nil,fun _ => rfl,.const 1,.const 0⟩

theorem C.cons (h : C m Γ f) (b : Bool) : C m Γ (fun x => b :: f x) := by
  obtain ⟨e,he,ht,hl⟩ := h
  exact ⟨.cons b e,fun x => congrArg (List.cons b) (he x),ht.add (.const 1),hl.add (.const 1)⟩

theorem C.tail (h : C m Γ f) : C m Γ (fun x => (f x).tail) := by
  obtain ⟨e,he,ht,hl⟩ := h
  exact ⟨.tail e,fun x => congrArg List.tail (he x),ht.add (.const 1),
    hl.mono (fun x => by simp)⟩

theorem C.cond (hs : C m Γ s) (v : Option Bool) (hf : C m Γ f) (hg : C m Γ g) :
    C m Γ (fun x => if (s x).head? = v then f x else g x) := by
  obtain ⟨e,he,ht,_⟩ := hs
  obtain ⟨i,hi,it,il⟩ := hf
  obtain ⟨j,hj,jt,jl⟩ := hg
  refine ⟨.cond e v i j,fun x => ?_,((ht.add (it.add jt)).add (.const 1)).mono (fun x => ?_),
    (il.add jl).mono (fun x => ?_)⟩
  · simp only [Term.run,he]; split <;> simp only [hi,hj]
  · simp only [Term.run]; split <;> omega
  · dsimp only; split <;> omega

private theorem iter_bound (e : Term) (ρ : Store) (s : Bits) (a : ℕ → Bits) (n r : ℕ)
    (h : ∀ i, i < n → let v := e.run (a i :: s.drop i :: unary i :: ρ); v.1 = a (i+1) ∧ v.2 ≤ r) :
    (iter e.run ρ s (a 0) n).1 = a n ∧ (iter e.run ρ s (a 0) n).2 ≤ 1+n*(r+1) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    obtain ⟨ha,ht⟩ := ih fun i hi => h i (by omega)
    obtain ⟨hb,hu⟩ := h n (by omega)
    simp only [iter,ha,hb,Nat.succ_mul]; exact ⟨trivial,by omega⟩

theorem C.fold (hs : C m Γ s) (a : X → ℕ → Bits) (hz : C m Γ (fun x => a x 0))
    (ht : C (fun y : StepsOf s => m y.1) (frame Γ s a) (fun y => a y.1 (y.2.val+1))) :
    C m Γ (fun x => a x (s x).length) := by
  obtain ⟨src,hsrc,st,sl⟩ := hs
  obtain ⟨z,hz,zt,zl⟩ := hz
  obtain ⟨e,he,⟨r,hr,rt⟩,⟨p,hp,pl⟩⟩ := ht
  have H (x : X) := iter_bound e (Γ x) (s x) (a x) (s x).length (r (m x))
    (fun i hi => ⟨he ⟨x,i,hi⟩,rt ⟨x,i,hi⟩⟩)
  have rb : Bound m (fun x => r (m x)) := ⟨_,hr,fun _ => le_rfl⟩
  have pb : Bound m (fun x => p (m x)) := ⟨_,hp,fun _ => le_rfl⟩
  refine ⟨.fold src z e,fun x => ?_,(((st.add zt).add ((Bound.const 1).add
    (sl.mul (rb.add (.const 1))))).add (.const 1)).mono (fun x => ?_), (zl.add pb).mono (fun x => ?_)⟩
  · simp only [Term.run,hsrc,hz]; exact (H x).1
  · simp only [Term.run,hsrc,hz]; have := (H x).2; omega
  · dsimp only
    cases h : (s x).length with
    | zero => exact Nat.le_add_right ..
    | succ n => exact (pl ⟨x,n,by omega⟩).trans (Nat.le_add_left ..)

theorem C.acc (s : X → Bits) (a : X → ℕ → Bits)
    (h : Bound (fun y : StepsOf s => m y.1) (fun y => (a y.1 y.2.val).length)) :
    C (fun y : StepsOf s => m y.1) (frame Γ s a) (fun y => a y.1 y.2.val) :=
  C.pick 0 (fun _ => rfl) h

theorem C.rest (hs : C m Γ s) (a : X → ℕ → Bits) :
    C (fun y : StepsOf s => m y.1) (frame Γ s a) (fun y => (s y.1).drop y.2.val) :=
  C.pick 1 (fun _ => rfl) ((hs.bound.pull (fun y : StepsOf s => y.1)).mono (fun y => by simp))

theorem C.idx (hs : C m Γ s) (a : X → ℕ → Bits) :
    U (fun y : StepsOf s => m y.1) (frame Γ s a) (fun y => y.2.val) :=
  C.pick 2 (fun _ => rfl) ((hs.bound.pull (fun y : StepsOf s => y.1)).mono
    (fun y => by rw [unary_length]; exact y.2.isLt.le))

theorem U.bits (h : U m Γ a) : C m Γ (fun x => unary (a x)) := h

theorem U.bound (h : U m Γ a) : Bound m a := by simpa using h.bits.bound

theorem U.congr (h : U m Γ a) (he : ∀ x, a x = b x) : U m Γ b := funext he ▸ h

theorem U.pull (h : U m Γ a) (r : Y → X) : U (fun y => m (r y)) (fun y => Γ (r y)) (fun y => a (r y)) :=
  h.bits.pull r

theorem U.skip (h : U m Γ a) (v : X → Bits) : U m (fun x => v x :: Γ x) a := h.bits.skip v

theorem U.up (h : U m Γ a) (s : X → Bits) (v : X → ℕ → Bits) :
    U (fun y : StepsOf s => m y.1) (frame Γ s v) (fun y => a y.1) := h.bits.up s v

theorem U.const (k : ℕ) : U m Γ (fun _ => k) := by
  induction k with
  | zero => exact C.nil
  | succ k ih => exact (ih.bits.cons true).congr fun _ => (unary_succ k).symm

theorem C.length (h : C m Γ f) : U m Γ (fun x => (f x).length) := by
  let a (_ : X) (i : ℕ) := unary i
  exact h.fold a .nil (((h.idx a).bits.cons true).congr fun y => (unary_succ _).symm)

theorem C.drop (h : C m Γ f) (hu : U m Γ a) : C m Γ (fun x => (f x).drop (a x)) := by
  let s (x : X) := unary (a x)
  let v (x : X) (i : ℕ) := (f x).drop i
  have acc := C.acc (Γ := Γ) s v ((h.bound.pull (fun y : StepsOf s => y.1)).mono
    (fun y => by simp [v]))
  exact (hu.bits.fold v (h.congr fun x => by simp [v])
    (acc.tail.congr fun y => by simp [v])).congr fun x => by simp [v]

theorem C.bit (h : C m Γ f) (hu : U m Γ a) : U m Γ (fun x => ((f x)[a x]?.getD false).toNat) := by
  apply ((h.drop hu).cond (some true) (U.const 1).bits (U.const 0).bits).congr
  intro x
  dsimp only
  rw [List.head?_drop]
  cases (f x)[a x]? with
  | none => rfl
  | some b => cases b <;> rfl

end Multi.TM
