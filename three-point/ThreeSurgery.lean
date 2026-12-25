module
public import ThreeTrace

@[expose] public section
namespace ThreePoint
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {x y z : Point I} {L M P Q : List (Gate I)} {g : Gate I} {i : I}

variable {T : Point I → Point I} {f w : Wire I}

theorem surTail (pr : Program (P ++ Q)) : Program Q := by
  induction P with
  | nil => exact pr
  | cons h P ih => cases pr with | cons p _ _ => exact ih p

theorem surInput (L : List (Gate I)) (i : I) : Avail L (input i) :=
  .inr (.inl ⟨i, Signed.refl _⟩)

theorem surKeep (a : Avail L f) (g : Gate I) : Avail (g :: L) f := by
  rcases a with c | v | ⟨h, m, s⟩
  · exact .inl c
  · exact .inr (.inl v)
  · exact .inr (.inr ⟨h, List.mem_cons_of_mem _ m, s⟩)

private theorem surSplit (a : Avail (g :: L) f) : Signed f g.val ∨ Avail L f := by
  rcases a with c | v | ⟨h, m, s⟩
  · exact .inr (.inl c)
  · exact .inr (.inr (.inl v))
  rcases List.mem_cons.mp m with rfl | m
  · exact .inl s
  · exact .inr (.inr (.inr ⟨h, m, s⟩))

private theorem surSign (a : Avail L f) (b : Bool) : Avail L (fun u => f u ^^ b) := by
  have s : Signed (fun u => f u ^^ b) f := ⟨b, fun _ => rfl⟩
  rcases a with ⟨c, e⟩ | ⟨j, h⟩ | ⟨g, m, h⟩
  · exact .inl ⟨c ^^ b, fun u => by simp only [e]⟩
  · exact .inr (.inl ⟨j, s.trans h⟩)
  · exact .inr (.inr ⟨g, m, s.trans h⟩)

theorem surBool (p : Bool → Bool) (ne : p false ≠ p true) (a : Bool) :
    p a = (a ^^ p false) := by
  cases a <;> cases h : p false <;> cases k : p true <;> simp_all

theorem surUnary (a : Avail L f) (p : Bool → Bool) : Avail L (fun u => p (f u)) := by
  by_cases e : p false = p true
  · have const (b) : p b = p true := by cases b; exact e; rfl
    exact .inl ⟨p true, fun u => const (f u)⟩
  have eq : (fun u => p (f u)) = fun u => f u ^^ p false := funext fun u => surBool p e (f u)
  rw [eq]
  exact surSign a _

def surOff (i : I) (u v : Point I) : Prop := ∀ j, j ≠ i → u j = v j

theorem surIndependent (pr : Program Q) (av : Avoids i Q)
    {u v : Point I} (e : surOff i u v) :
    ∀ f, Avail Q f → ¬ Signed f (input i) → f u = f v := by
  induction pr with
  | nil =>
    rintro f (⟨_, h⟩ | ⟨j, b, h⟩ | ⟨_, m, _⟩) ns
    · exact (h u).trans (h v).symm
    · have ji : j ≠ i := by rintro rfl; exact ns ⟨b, h⟩
      rw [h, h v, input, input, e j ji]
    · cases m
  | @cons Q g _ al ar ih =>
    have a := av g List.mem_cons_self
    have old := ih (fun h m => av h (List.mem_cons_of_mem _ m))
    intro f af ns
    rcases surSplit af with ⟨b, h⟩ | h
    · rw [h, h v, Gate.val, Gate.val, old g.left al a.1, old g.right ar a.2]
    · exact old f h ns

-- The replacement input T(u) may collapse rows. The replay still agrees
-- on its entire image, except for direct uses of the original literal.
def surSim (i : I) (T : Point I → Point I) (L M : List (Gate I)) : Prop :=
  ∀ f, Avail L f → ¬ Signed f (input i) → ∃ h, Avail M h ∧ ∀ u, h (T u) = f u

private theorem surStep (sim : surSim i T L M) (a : Avail M f)
    (e : ∀ u, f (T u) = g.val u) : surSim i T (g :: L) M := by
  intro h ah ns
  rcases surSplit ah with ⟨b, eq⟩ | h'
  · exact ⟨_, surSign a b, fun u => by rw [e, eq]⟩
  · exact sim h h' ns

private theorem surVary (x y z : Point I) (g : Gate I) (L : List (Gate I)) :
    varying x y z (g :: L) = varying x y z L +
      if g.val x = g.val y ∧ g.val y = g.val z then 0 else 1 := by
  simp only [varying, List.filter_cons, decide_eq_true_eq]
  split <;> simp_all

-- Rebuild only the consumers of g, leaving its entire input program Q intact.
theorem surReplay (pr : Program (P ++ g :: Q)) (ap : Avoids i P) (aq : Avoids i Q)
    (off : ∀ u, surOff i u (T u)) (s : Bool) (hit : ∀ u, (T u i ^^ s) = g.val u) :
    ∃ M, Program M ∧ M.length + 1 = (P ++ g :: Q).length ∧
      (∀ f, Avail Q f → Avail M f) ∧ surSim i T (P ++ g :: Q) M ∧
      ∀ mark : Wire I → Bool, mark g.val = true →
        (∀ f h : Wire I, (∀ u, h (T u) = f u) → mark h = mark f) →
        (M.filter fun k => mark k.val).length <
          ((P ++ g :: Q).filter fun k => mark k.val).length := by
  induction P with
  | nil =>
    cases pr with
    | cons pq _ _ =>
      refine ⟨Q, pq, rfl, fun _ h => h, ?_, ?_⟩
      · apply surStep (f := fun u => u i ^^ s) _ (surSign (surInput Q i) s) hit
        intro f a ns
        exact ⟨f, a, fun u => (surIndependent pq aq (off u) f a ns).symm⟩
      · intro mark ng _
        simp [ng]
  | cons h P ih =>
    cases pr with
    | cons p al ar =>
      obtain ⟨M, pm, len, keep, sim, less⟩ := ih p
        (fun k hk => ap k (List.mem_cons_of_mem _ hk))
      have ah := ap h List.mem_cons_self
      obtain ⟨l, ml, el⟩ := sim h.left al ah.1
      obtain ⟨r, mr, er⟩ := sim h.right ar ah.2
      let k : Gate I := ⟨l, r, h.op⟩
      have ek (u) : k.val (T u) = h.val u := by simp [k, Gate.val, el, er]
      refine ⟨k :: M, .cons pm ml mr, congrArg Nat.succ len,
        fun f a => surKeep (keep f a) k, ?_, ?_⟩
      · apply surStep (f := k.val) _ (.inr (.inr ⟨k, List.mem_cons_self, Signed.refl _⟩)) ek
        intro f a ns
        obtain ⟨w, mw, ew⟩ := sim f a ns
        exact ⟨w, surKeep mw k, ew⟩
      · intro mark ng same
        have bound := less mark ng same
        simp only [List.cons_append, List.filter_cons, same _ _ ek]
        split <;> simpa using bound

private theorem surRich (sim : surSim i T L M) (a : Avail M w)
    (wx : w (T x) = x i) (wy : w (T y) = y i) (wz : w (T z) = z i)
    (rich : Rich L x y z) : Rich M (T x) (T y) (T z) := by
  apply rich_transfer rich
  intro f af
  by_cases h : Signed f (input i)
  · obtain ⟨b, e⟩ := h
    refine ⟨_, surSign a b, ?_, ?_, ?_⟩ <;> simp [wx, wy, wz, e, input]
  obtain ⟨q, aq, eq⟩ := sim f af h
  exact ⟨q, aq, eq x, eq y, eq z⟩

theorem surGate (pr : Program (g :: Q)) (aq : Avoids i Q)
    (port : (Signed g.left (input i) ∧ ¬ Signed g.right (input i)) ∨
      (Signed g.right (input i) ∧ ¬ Signed g.left (input i))) :
    ∃ (w : Wire I) (op : Bool → Bool → Bool), Avail Q w ∧
      (∀ {u v}, surOff i u v → w u = w v) ∧ ∀ u, g.val u = op (u i) (w u) := by
  cases pr with
  | cons pq al ar =>
    rcases port with ⟨⟨b, e⟩, ns⟩ | ⟨⟨b, e⟩, ns⟩
    · exact ⟨g.right, fun a c => g.op (a ^^ b) c, ar,
        fun {_ _} h => surIndependent pq aq h _ ar ns, fun u => by simp only [Gate.val, e, input]⟩
    · exact ⟨g.left, fun a c => g.op c (a ^^ b), al,
        fun {_ _} h => surIndependent pq aq h _ al ns, fun u => by simp only [Gate.val, e, input]⟩

theorem surExt {u v : Point I} (h : surOff i u v) (e : u i = v i) : u = v := by
  funext j
  by_cases ji : j = i
  · exact ji.symm ▸ e
  · exact h j ji

private theorem surSpan [Fintype I] (x y z : Point I) (off : ∀ u, surOff i u (T u)) :
    spanSize x y z ≤ spanSize (T x) (T y) (T z) + 1 ∧
    (spanSize x y z = spanSize (T x) (T y) (T z) + 1 →
      T x i = T y i ∧ T y i = T z i) := by
  let S := univ.filter fun j => ¬ (T x j = T y j ∧ T y j = T z j)
  have sub : spanSize x y z ≤ (insert i S).card := by
    apply card_le_card
    intro j hj
    by_cases e : j = i
    · exact mem_insert.mpr (.inl e)
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩))
    rw [← off x j e, ← off y j e, ← off z j e]
    exact (mem_filter.mp hj).2
  refine ⟨sub.trans (card_insert_le _ _), ?_⟩
  intro h
  by_contra hn
  have m : i ∈ S := mem_filter.mpr ⟨mem_univ _, hn⟩
  rw [insert_eq_of_mem m] at sub
  rw [h] at sub
  exact Nat.not_succ_le_self S.card sub

-- If every row of the sibling enables the gate, the replacement is a shear.
-- When the new input is constant on the triple, a unary function of the
-- retained sibling recovers the old input there, including degenerate gates.
private theorem surShear [Fintype I] (off : ∀ u, surOff i u (T u))
    (p : Bool → Bool) (shift : ∀ u, T u i = (u i ^^ p (w u)))
    (fixed : ∀ u, w (T u) = w u) (aw : Avail M w)
    (sim : surSim i T L M) (af : Avail M f) (out : ∀ u, f (T u) = triple x y z u) :
    Function.Injective T ∧ Avail M (triple (T x) (T y) (T z)) ∧
    (spanSize x y z = spanSize (T x) (T y) (T z) + 1 →
      Rich L x y z → Rich M (T x) (T y) (T z)) := by
  have inv : Function.Involutive T := by
    intro u
    symm
    refine surExt (i := i) (fun j hj => (off u j hj).trans (off (T u) j hj)) ?_
    rw [shift, fixed, shift]
    simp
  refine ⟨inv.injective, ?_, ?_⟩
  · have eq : triple (T x) (T y) (T z) = f := by
      funext v
      obtain ⟨u, rfl⟩ := inv.surjective v
      rw [out]
      apply Bool.eq_iff_iff.mpr
      simp only [triple, decide_eq_true_eq, inv.injective.eq_iff]
    rwa [eq]
  · intro drop
    obtain ⟨a, b⟩ := (surSpan x y z off).2 drop
    let q := fun t => T y i ^^ p t
    have recover (u) (e : T u i = T y i) : q (w (T u)) = u i := by
      unfold q
      rw [fixed, ← e, shift]
      simp
    exact surRich sim (surUnary aw q) (recover x a) (recover y rfl) (recover z b.symm)

-- On a disabled row, replacing the primary by the signed gate value
-- identifies the row with its flip. Safety forbids either from accepting.
private theorem surEnabled (safe : Safe x y z i) (off : ∀ u, surOff i u (T u))
    (indep : ∀ {u v}, surOff i u v → w u = w v)
    (op : Bool → Bool → Bool) (s : Bool)
    (ti : ∀ u, T u i = (op (u i) (w u) ^^ s))
    (out : ∀ u, f (T u) = triple x y z u) (u : Point I) (pos : triple x y z u = true) :
    op false (w u) ≠ op true (w u) := by
  intro eq
  let v : Point I := fun j => if j = i then !(u j) else u j
  have uv : surOff i u v := fun j hj => by simp [v, hj]
  have const (a) : op a (w u) = op true (w u) := by cases a; exact eq; rfl
  have same : T u = T v := by
    refine surExt (i := i) (fun j hj =>
      ((off u j hj).symm.trans (uv j hj)).trans (off v j hj)) ?_
    rw [ti, ti v, ← indep uv, const, const (v i)]
  have pos' : triple x y z v = true := by rw [← out v, ← same, out, pos]
  have e := congrFun (safe u v pos pos' uv) i
  simp [v] at e

private theorem surMask (sim : surSim i T L M) (pm : Program M)
    (aw : Avail M w) (af : Avail M f) (out : ∀ u, f (T u) = triple x y z u)
    (enable : Bool → Prop) (pos : ∀ u, triple x y z u = true → enable (w u))
    (fixed : ∀ u, enable (w u) → T u = u) :
    ∃ k : Gate I, Program (k :: M) ∧ Avail (k :: M) (triple x y z) ∧
      varying x y z (k :: M) = varying x y z M ∧
      (Rich L x y z → Rich (k :: M) x y z) := by
  let k : Gate I := ⟨f, w, fun a b => a && decide (enable b)⟩
  have eq : k.val = triple x y z := by
    funext u
    change (f u && decide (enable (w u))) = _
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, decide_eq_true_eq]
    have same (h : enable (w u)) : f u = triple x y z u := by
      simpa only [fixed u h] using out u
    exact ⟨fun ⟨a, b⟩ => (same b).symm.trans a,
      fun p => ⟨(same (pos u p)).trans p, pos u p⟩⟩
  refine ⟨k, .cons pm af aw, .inr (.inr ⟨k, List.mem_cons_self, eq ▸ Signed.refl _⟩), ?_, ?_⟩
  · rw [surVary, eq]
    simp [triple]
  · have extended : surSim i T L (k :: M) := by
      intro h ah ns
      obtain ⟨q, aq, e⟩ := sim h ah ns
      exact ⟨q, surKeep aq k, e⟩
    have ex := fixed x (pos x (by simp [triple]))
    have ey := fixed y (pos y (by simp [triple]))
    have ez := fixed z (pos z (by simp [triple]))
    intro rich
    simpa only [ex, ey, ez] using surRich extended (surInput (k :: M) i)
      (congrFun ex i) (congrFun ey i) (congrFun ez i) rich

/-- Eliminate a sole primary use by an invertible change of coordinates,
or bypass it and mask the output, reducing variation on the accepting rows. -/
theorem single_surgery {I : Type} [Fintype I] {x y z : Point I} {L : List (Gate I)}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pr : Program L) (out : Avail L (triple x y z))
    (full : Full x y z) (i : I) (safe : Safe x y z i) (one : Single L i) :
    ∃ (a b c : Point I) (M : List (Gate I)), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Program M ∧ Avail M (triple a b c) ∧
      ((M.length < L.length ∧ spanSize x y z ≤ spanSize a b c + 1 ∧
        (spanSize x y z = spanSize a b c + 1 → Rich L x y z → Rich M a b c)) ∨
       (M.length = L.length ∧ varying a b c M < varying x y z L ∧
        spanSize a b c = spanSize x y z ∧ (Rich L x y z → Rich M a b c))) := by
  obtain ⟨P, g, Q, rfl, ap, aq, port⟩ := one
  obtain ⟨w, op, aw, indep, gate⟩ := surGate (surTail pr) aq port
  -- Choose the polarity to fix the row x whenever its sibling value enables.
  let s := op false (w x)
  let T : Point I → Point I := fun u j => if j = i then g.val u ^^ s else u j
  have off (u) : surOff i u (T u) := fun j hj => by simp [T, hj]
  have hit (u) : (T u i ^^ s) = g.val u := by simp [T]
  obtain ⟨M, pm, len, keep, sim, less⟩ := surReplay pr ap aq off s hit
  have ns : ¬ Signed (triple x y z) (input i) := fun h =>
    triple_not_avail_nil x y z xy xz yz (.inr (.inl ⟨i, h⟩))
  obtain ⟨f, af, agrees⟩ := sim _ out ns
  have ti (u) : T u i = (op (u i) (w u) ^^ s) := by simp [T, gate]
  let enable := fun b => op false b ≠ op true b
  have shift (u) (h : enable (w u)) : T u i = (u i ^^ (op false (w u) ^^ s)) := by
    rw [ti, surBool (fun a => op a (w u)) h (u i), Bool.xor_assoc]
  by_cases all : ∀ b, enable b
  · obtain ⟨inj, output, rich⟩ := surShear off (fun b => op false b ^^ s)
      (fun u => shift u (all _)) (fun u => (indep (off u)).symm) (keep _ aw) sim af agrees
    exact ⟨T x, T y, T z, M, inj.ne xy, inj.ne xz, inj.ne yz, pm, output,
      .inl ⟨len ▸ Nat.lt_succ_self M.length, (surSpan x y z off).1, rich⟩⟩
  · obtain ⟨b, disabled⟩ := not_forall.mp all
    have pos : ∀ u, triple x y z u = true → enable (w u) :=
      surEnabled safe off indep op s ti agrees
    have fixed (u) (hu : enable (w u)) : T u = u := by
      have ex := pos x (by simp [triple])
      have eq : w u = w x := by
        have a : w u ≠ b := fun e => disabled (e ▸ hu)
        have c : w x ≠ b := fun e => disabled (e ▸ ex)
        cases b <;> simp_all only [Bool.not_eq_true, Bool.not_eq_false]
      symm
      apply surExt (off u)
      rw [shift u hu, eq]
      simp [s]
    have ex := fixed x (pos x (by simp [triple]))
    have ey := fixed y (pos y (by simp [triple]))
    have ez := fixed z (pos z (by simp [triple]))
    have ng : ¬ (g.val x = g.val y ∧ g.val y = g.val z) := by
      rw [← hit x, ← hit y, ← hit z, ex, ey, ez, Bool.xor_left_inj, Bool.xor_left_inj]
      exact full i
    obtain ⟨k, pk, output, count, rich⟩ := surMask sim pm (keep _ aw) af agrees enable pos fixed
    have decrease := less (fun f => decide (¬ (f x = f y ∧ f y = f z))) (decide_eq_true ng)
      (fun f h e => by simp only [← e x, ← e y, ← e z, ex, ey, ez])
    exact ⟨x, y, z, k :: M, xy, xz, yz, pk, output,
      .inr ⟨len, count.trans_lt decrease, rfl, rich⟩⟩

#check single_surgery
#print axioms single_surgery
end
end ThreePoint
