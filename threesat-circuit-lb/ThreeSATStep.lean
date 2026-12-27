module

public import ThreeSATDag

@[expose] public section

namespace ThreeSAT.Circuit
variable {V : Type} {A B : Finset V} {F : Fn V} {C : Circuit A F}
  {x y z : V} {g h i j u w : Node V} {a b c d e : Bool} {ρ : (V → Bool) → V → Bool}

/-- A bypass not incident on a blanked gate survives deletion of that gate. -/
theorem Edge.bypass_blank (p : C.Edge i j) (r : Fix A B ρ) (k : Fixed (C.restricted ρ) i)
    (ne : j ≠ w) (no : ¬C.Edge w j) : C.Bypass B (blank (C.restricted ρ) w) j := by
  obtain ⟨v, o, q⟩ := p.view
  obtain ⟨t, ht⟩ := k
  have nv : v ≠ w := by rintro rfl; exact no q.right
  refine ⟨p.1, ?_⟩
  rw [blank_other ne]
  convert (q.right.blank_route r nv).unary (o.run t) using 1
  funext s
  exact (q.eqn (ρ s)).trans (congrArg (fun b => o.run b (C.restricted ρ v s)) (ht s))

theorem blank_bypass (C : Circuit A F) (hg : g ∈ C.gates) (B : Finset V)
    (v : Node V → Fn V) : C.Bypass B (blank v g) g :=
  ⟨hg, by rw [blank_self]; exact .fixed false⟩

theorem At.exclude {o : Gate} (p : C.At g i j o) (h₁ : w ≠ i) (h₂ : w ≠ j) : ¬C.Edge w g :=
  fun t => (p.ports t).elim h₁ h₂

theorem Hard.mux (H : C.Hard) (p : C.At g (.inl x) (.inl y) (.mul a b c))
    (l : C.Arm g x a w) (r : C.Arm g y b i) (bot : C.Bottom w)
    (s : C.At h g w (.mul (!c) d e)) : False := by
  classical
  obtain ⟨v, t, f, q⟩ := l.other
  obtain ⟨v', t', f', q'⟩ := r.other
  have wi := H.distinct_arms p l r
  have ih : i ≠ h := by rintro rfl; exact r.apart s.left
  have nw : ¬C.Edge w i := fun k => ih (l.alternate h s.right i k)
  obtain ⟨j, ej⟩ := H.min.child q'.1 (r.notOut H.mixed)
  have gj : g ≠ j := by rintro rfl; exact Bottom.noGate ⟨_, _, _, p⟩ ej q'.1
  have wj : w ≠ j := by rintro rfl; exact bot.noGate ej q'.1
  have jh : j ≠ h := by rintro rfl; exact s.exclude r.ne.symm wi.symm ej
  have nj : ¬C.Edge w j := fun k => jh (l.alternate h s.right j k)
  have edge := H.child_form q p.left l.ne.symm s.right
  obtain ⟨o', d', e', eq⟩ := edge
  have hd : d = !f := by
    have eq' : C.At h w g (.mul d (!c) e) := s.symm
    have gw := l.ne
    rcases eq'.2 with m | m <;> rcases eq.2 with n | n <;>
      have k := m.symm.trans n <;> simp [Gate.flip] at k <;> grind
  subst d
  let R := put y (!b)
  have hy := p.right.source
  have fix := fix_one hy (!b)
  have vy : ∀ t, C.restricted R (.inl y) t = !b := fun t =>
    (C.input y hy _).trans (put_self _ _ _)
  have fx : Free (Prior (A.erase y) C.gates h) (blank (C.restricted R) w)
      (C.restricted R (.inl x)) :=
    (p.left.blank_route fix (p.left.ne_gate q.1)).mono fun _ z => ⟨z.1, lt_trans z.2 s.left.lt⟩
  have fv : Free (Prior (A.erase y) C.gates h) (blank (C.restricted R) w)
      (C.restricted R v) :=
    (q.right.blank_route fix q.right.ne).mono fun _ z => ⟨z.1, lt_trans z.2 s.right.lt⟩
  have rew : C.Rewrite (A.erase y) (F ∘ R) (blank (C.restricted R) w) := by
    apply (l.alternate h s.right).rewrite q.1 (l.notOut H.mixed) fix
    refine .inr ⟨.mul (!a) (!t) e, _, _, ?_, fx, fv, ?_⟩
    · rw [s.weight]; exact le_rfl
    · funext u
      change C.val h (R u) = (Gate.mul (!a) (!t) e).run (C.val (.inl x) (R u)) (C.val v (R u))
      rw [s.eqn, p.eqn, q.eqn, show C.val (.inl y) (R u) = !b from vy u]
      exact Gate.mux ..
  exact H.stuck.four fix (erase_one hy) rew
    (p.right.bypass_blank fix ⟨!b, vy⟩ l.ne (fun k => Bottom.noGate ⟨_,_,_,p⟩ k q.1))
    (C.blank_bypass q.1 _ _) (q'.left.bypass_blank fix ⟨!b, vy⟩ wi.symm nw)
    (ej.bypass_blank fix ⟨f', q'.kill vy⟩ wj.symm nj) l.ne r.ne gj wi wj ej.ne

theorem Hard.var_sibling (H : C.Hard) (p : C.At g (.inl x) (.inl y) (.mul a b c))
    (l : C.Arm g x a i) (r : C.Arm g y b j)
    (s : C.At h g (.inl z) (.mul (!c) d e)) : False := by
  classical
  have zx : z ≠ x := by
    rintro rfl
    have eh := (l.two h s.right).resolve_left s.left.ne.symm
    exact l.apart (eh ▸ s.left)
  have zy : z ≠ y := by
    rintro rfl
    have eh := (r.two h s.right).resolve_left s.left.ne.symm
    exact r.apart (eh ▸ s.left)
  have hx := p.left.source
  have hy := p.right.source
  have hz := s.right.source
  have another : ∃ q, C.Edge (.inl z) q ∧ q ≠ h := by
    by_contra! only
    have sub : ({z,x,y} : Finset V) ⊆ A := Finset.insert_subset hz
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    have xy : y ≠ x := fun k => H.min.separate p (congrArg Sum.inl k.symm)
    let base := put x (!a) (fun _ => !b)
    obtain ⟨t, u, ht, same, n⟩ := H.mixed.2 _ sub ((Finset.card_insert_le _ _).trans
      (by have := Finset.card_insert_le x ({y} : Finset V); simp at this; omega))
      (put z false base) (put z true base) ⟨z, by simp, by simp⟩
    have k := ht x (by simp); have m := ht y (by simp)
    simp only [put_other zx.symm, base, put_self] at k
    simp only [put_other zy.symm, base, put_other xy] at m
    apply n; apply C.block t u (fun w => w = .inl z)
    · intro v _ neq
      have mem : v ∈ ({z,x,y} : Finset V) := by by_contra k; exact neq (same v k)
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · rfl
      · exact (neq (k.1.trans k.2.symm)).elim
      · exact (neq (m.1.trans m.2.symm)).elim
    · rintro _ rfl; exact C.notOut_input H.mixed hz
    · rintro _ q rfl hq; right
      rw [only q hq, s.eqn, s.eqn u, p.eqn, p.eqn u, C.input _ hx, C.input _ hx,
        C.input _ hy, C.input _ hy, k.1, k.2, m.1, m.2]
      simp
  obtain ⟨q, eq, n⟩ := another
  have sh : C.At h (.inl z) g (.mul d (!c) e) := s.symm
  have gq : g ≠ q := by
    rintro rfl; exact p.exclude (by simpa using zx) (by simpa using zy) eq
  obtain ⟨k, ek, nk⟩ := H.min.outside H.mixed sh eq
  have gk := ne_of_apply_ne level (lt_trans s.left.lt ek.lt).ne
  have fix := fix_one hz d
  have only := l.single _ s.left
  have rew := only.rewrite p.1 (p.notOut H.mixed) fix (by
    left; rw [funext sh.killed]; exact .fixed e)
  exact H.stuck.four fix (erase_one hz) rew (C.blank_bypass p.1 _ _)
    ⟨s.1, by rw [blank_other s.left.ne.symm, funext sh.killed]; exact .fixed e⟩
    (eq.bypass_blank fix ⟨d, fun t => (C.input z hz _).trans (put_self _ _ _)⟩ gq.symm
      (fun k => n (only _ k)))
    (ek.bypass_blank fix ⟨e, sh.killed⟩ gk.symm (fun k' => ek.ne.symm (only _ k')))
    s.left.ne gq gk n.symm ek.ne nk.symm

/-- Nodes outside the five forced losses in the two-bit configuration. -/
def Outside (g w h i j k : Node V) := k ≠ g ∧ k ≠ w ∧ k ≠ h ∧ k ≠ i ∧ k ≠ j

/-- The small-DAG counting argument. A changed escape wire has a unique fixed
parent, and that parent is neither of the alternate arms. Hence the alternate
arms must collide, or the count is already large enough. In the collision case
the common child is fixed, and its own child supplies the missing loss. -/
theorem fork_count {P : Node V → Prop}
    (bp : C.Bottom g) (bq : C.Bottom w) {o : Gate} (s : C.At h g w o)
    (hi : i ∈ C.gates) (hj : j ∈ C.gates) (ij : i ≠ j)
    (ih : i ≠ h) (jh : j ≠ h) (iw : i ≠ w) (jw : j ≠ w) (ig : i ≠ g) (jg : j ≠ g)
    (avoid : ¬C.Edge i j) (avoid' : ¬C.Edge j i)
    (pi : P i) (pj : P j) (ph : P h)
    (live : ∀ k ∈ C.gates, P k → ∃ t, C.Edge k t)
    (both : ∀ a b t, a ≠ b → C.Edge a t → C.Edge b t → P a → P b → P t)
    (first : ∃ r, C.Edge h r ∧ Outside g w h i j r)
    (last : ∃ k t, Outside g w h i j k ∧ C.Edge t k ∧ P t ∧ ¬P k ∧ t ≠ i ∧ t ≠ j)
    (small : ∀ a b c, Outside g w h i j a → Outside g w h i j b → Outside g w h i j c →
      (∃ t, C.Edge t a ∧ P t) → (∃ t, C.Edge t b ∧ P t) → (∃ t, C.Edge t c ∧ P t) →
      a ≠ b → a ≠ c → b ≠ c → False) : False := by
  obtain ⟨k, t, ko, tk, pt, nk, ti, tj⟩ := last
  have ng : ∀ {x y}, x ∈ C.gates → C.Edge x y → y ≠ g ∧ y ≠ w := by
    intro x y hx e
    constructor <;> rintro rfl
    · exact bp.noGate e hx
    · exact bq.noGate e hx
  obtain ⟨a, ia⟩ := live i hi pi
  obtain ⟨b, jb⟩ := live j hj pj
  have ao : Outside g w h i j a := ⟨(ng hi ia).1, (ng hi ia).2,
    by rintro rfl; exact s.exclude ig iw ia, ia.ne.symm, by rintro rfl; exact avoid ia⟩
  have bo : Outside g w h i j b := ⟨(ng hj jb).1, (ng hj jb).2,
    by rintro rfl; exact s.exclude jg jw jb, by rintro rfl; exact avoid' jb, jb.ne.symm⟩
  have ak : a ≠ k := by rintro rfl; exact nk (both _ _ _ ti tk ia pt pi)
  have bk : b ≠ k := by rintro rfl; exact nk (both _ _ _ tj tk jb pt pj)
  have ab : a = b := by
    by_contra ne
    exact small a b k ao bo ko ⟨_, ia, pi⟩ ⟨_, jb, pj⟩ ⟨_, tk, pt⟩ ne ak bk
  subst b
  obtain ⟨r, hr, ro⟩ := first
  obtain ⟨_, gate⟩ := ia.pair jb ij
  have ar : a ≠ r := by rintro rfl; exact gate.exclude ih.symm jh.symm hr
  have rk : r = k := by
    by_contra ne
    exact small a r k ao ro ko ⟨_, ia, pi⟩ ⟨_, hr, ph⟩ ⟨_, tk, pt⟩ ar ak ne
  subst r
  have pa := both _ _ _ ij ia jb pi pj
  obtain ⟨z, az⟩ := live _ ia.1 pa
  have zo : Outside g w h i j z := ⟨(ng ia.1 az).1, (ng ia.1 az).2,
    by rintro rfl; exact s.exclude ao.1 ao.2.1 az,
    (ne_of_apply_ne level (lt_trans ia.lt az.lt).ne).symm,
    (ne_of_apply_ne level (lt_trans jb.lt az.lt).ne).symm⟩
  have zk : z ≠ k := by rintro rfl; exact nk (both _ _ _ ao.2.2.1 az hr pa ph)
  exact small a z k ao zo ko ⟨_, ia, pi⟩ ⟨_, az, pa⟩ ⟨_, tk, pt⟩ az.ne ak zk

/-- In Case 5c the two secondary arms cannot feed each other. -/
theorem Hard.no_chain {v z : V} {t f k : Bool}
    (H : C.Hard) (p : C.At g (.inl x) (.inl y) (.mul a b c))
    (q : C.At w (.inl v) (.inl z) (.mul t f k))
    (l : C.Arm g x a i) (r : C.Arm g y b j)
    (s : C.At h g w (.mul (!c) (!k) e))
    (vx : v ≠ x) (zx : z ≠ x) (vy : v ≠ y) (zy : z ≠ y) :
    ¬C.Edge i j := by
  classical
  intro ij
  have xy : y ≠ x := fun k => H.min.separate p (congrArg Sum.inl k.symm)
  have vz : z ≠ v := fun k => H.min.separate q (congrArg Sum.inl k.symm)
  have hx := p.left.source
  have hy := p.right.source
  have hv := q.left.source
  have hz := q.right.source
  have sub : ({x,y,v,z} : Finset V) ⊆ A := Finset.insert_subset hx
    (Finset.insert_subset hy (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hz)))
  let base := put y (!b) (put v (!t) (fun _ => !f))
  have card : ({x,y,v,z} : Finset V).card ≤ 4 := by simp [Ne.symm xy, Ne.symm vx, Ne.symm zx,
    Ne.symm vy, Ne.symm zy, Ne.symm vz]
  obtain ⟨t₁, t₂, same, rest, n⟩ := H.mixed.2 _ sub card (put x false base) (put x true base)
    ⟨x, by simp, by simp⟩
  have ey := same y (by simp); have ev := same v (by simp); have ez := same z (by simp)
  simp only [put_other xy, base, put_self] at ey
  simp only [put_other vx, base, put_other vy, put_self] at ev
  simp only [put_other zx, base, put_other zy, put_other vz] at ez
  have hstop : C.val h t₁ = C.val h t₂ := by
    rw [s.eqn, s.eqn t₂, q.eqn, q.eqn t₂, C.input _ hv, C.input _ hv,
      C.input _ hz, C.input _ hz, ev.1, ev.2, ez.1, ez.2]
    simp
  have jstop : C.val j t₁ = C.val j t₂ := by
    obtain ⟨_, _, _, w⟩ := r.other
    rw [w.eqn, w.eqn t₂, C.input _ hy, C.input _ hy, ey.1, ey.2]
    simp
  apply n; apply C.block t₁ t₂ (fun z' => z' = .inl x ∨ z' = g ∨ z' = i)
  · intro a' _ neq
    have mem : a' ∈ ({x,y,v,z} : Finset V) := by by_contra k; exact neq (rest a' k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact (neq (ey.1.trans ey.2.symm)).elim
    · exact (neq (ev.1.trans ev.2.symm)).elim
    · exact (neq (ez.1.trans ez.2.symm)).elim
  · rintro _ (rfl | rfl | rfl)
    · exact C.notOut_input H.mixed hx
    · exact p.notOut H.mixed
    · exact l.notOut H.mixed
  · rintro _ m (rfl | rfl | rfl) em
    · exact .inl (.inr (l.two _ em))
    · exact .inr ((l.single _ s.left _ em).symm ▸ hstop)
    · exact .inr ((l.alternate _ ij _ em).symm ▸ jstop)

theorem Arm.immune (l : C.Arm g x a i) (p : C.At g (.inl x) (.inl y) (.mul a b c)) :
    C.perturb g c i = C.val i := by
  funext t
  by_cases hx : t x = a
  · apply C.perturb_same
    rw [p.eqn, C.input _ p.left.source, hx, Gate.kill]
  · obtain ⟨_, _, _, w⟩ := l.other
    have h : t x = !a := by cases k : t x <;> cases a <;> simp_all
    rw [w.perturb_eqn l.ne.symm, w.eqn, perturb_input, C.input _ p.left.source, h]
    simp

theorem Hard.fork (H : C.Hard) {v z : V} {t f k : Bool}
    (p : C.At g (.inl x) (.inl y) (.mul a b c))
    (q : C.At w (.inl v) (.inl z) (.mul t f k))
    (l : C.Arm g x a i) (r : C.Arm g y b j)
    (s : C.At h g w (.mul (!c) (!k) e)) (iw : i ≠ w) (jw : j ≠ w) : False := by
  classical
  have gw := H.min.separate s
  have ij := H.distinct_arms p l r
  have ih : i ≠ h := by rintro rfl; exact l.apart s.left
  have jh : j ≠ h := by rintro rfl; exact r.apart s.left
  have ax : ∀ u, C.Edge (.inl u) w → u ≠ x := by
    rintro _ ed rfl; exact (l.two _ ed).elim gw.symm iw.symm
  have ay : ∀ u, C.Edge (.inl u) w → u ≠ y := by
    rintro _ ed rfl; exact (r.two _ ed).elim gw.symm jw.symm
  have p' : C.At g (.inl y) (.inl x) (.mul b a c) := p.symm
  have avoid := H.no_chain p q l r s (ax v q.left) (ax z q.right) (ay v q.left) (ay z q.right)
  have avoid' := H.no_chain p' q r l s (ay v q.left) (ay z q.right) (ax v q.left) (ax z q.right)
  have li := l.immune p
  have rj := r.immune p'
  have bx : C.Bottom g := ⟨_, _, _, p⟩
  have bw : C.Bottom w := ⟨_, _, _, q⟩
  have hx := p.left.source
  have hy := p.right.source
  have xy : y ≠ x := fun d => H.min.separate p (congrArg Sum.inl d.symm)
  have hy' := Finset.mem_erase.mpr ⟨xy, hy⟩
  let R := put x (!a) ∘ put y (!b)
  let B := (A.erase x).erase y
  have fix : Fix A B R := (fix_one hx (!a)).trans (fix_one hy' (!b))
  have size : B.card + 2 = A.card := by
    dsimp [B]; have := erase_one hx; have := erase_one hy'; omega
  have ex : ∀ u, C.restricted R (.inl x) u = !a := by
    intro u; exact (C.input x hx _).trans (put_self _ _ _)
  have ey : ∀ u, C.restricted R (.inl y) u = !b := by
    intro u; exact (C.input y hy _).trans ((put_other xy _ _).trans (put_self _ _ _))
  let P := Fixed (C.restricted R)
  have pg : P g := ⟨!c, p.fire ex ey⟩
  have ph : P h := ⟨e, s.kill (p.fire ex ey)⟩
  have pi : P i := by obtain ⟨_,_,_,a'⟩ := l.other; exact ⟨_, a'.kill ex⟩
  have pj : P j := by obtain ⟨_,_,_,a'⟩ := r.other; exact ⟨_, a'.kill ey⟩
  have noout : ∀ m, P m → C.NotOut m := by
    rintro m ⟨d, hd⟩
    have sub : ({x,y} : Finset V) ⊆ A := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    apply C.notOut_of_fixed H.mixed sub ((Finset.card_insert_le _ _).trans (by simp))
      (put x (!a) (fun _ => !b)) d
    intro u hu
    have eq : R u = u := by
      funext z
      have ex' := hu x (by simp)
      have ey' := hu y (by simp)
      by_cases zx : z = x
      · subst z; simpa [R] using ex'.symm
      by_cases zy : z = y
      · subst z; simpa only [R, Function.comp_apply, put_other xy, put_self] using ey'.symm
      simp only [R, Function.comp_apply, put_other zx, put_other zy]
    exact (congrArg (C.val m) eq.symm).trans (hd u)
  have first : ∃ m, C.Edge h m ∧ Outside g w h i j m := by
    obtain ⟨z, m, hz, em, hm, diff⟩ := H.min.escape p.1 c (fun n => n = g ∨ n = h) (.inl rfl)
      (by rintro _ (rfl | rfl); exact noout _ pg; exact noout _ ph)
    rcases hz with rfl | rfl
    · exact (hm (.inr (l.single _ s.left _ em))).elim
    · exact ⟨m, em, fun k => hm (.inl k), (ne_of_apply_ne level (lt_trans s.right.lt em.lt).ne).symm,
        em.ne.symm, by rintro rfl; exact diff li, by rintro rfl; exact diff rj⟩
  have last : ∃ m n, Outside g w h i j m ∧ C.Edge n m ∧ P n ∧ ¬P m ∧ n ≠ i ∧ n ≠ j := by
    let T := fun n => n ∈ C.gates ∧ P n ∧ C.perturb g c n ≠ C.val n
    have tg : T g := by
      refine ⟨p.1, pg, ?_⟩
      intro hn
      apply H.min.essential C.original (g := g)
      refine ⟨p.1, ?_⟩
      have e' : C.val g = (fun _ => c) := by
        rw [← hn, perturb, dite_eq_left p.1, ite_eq_left rfl]
      rw [e']; exact .fixed c
    obtain ⟨n, m, hn, edge, out, diff⟩ := H.min.escape p.1 c T tg (fun n h => noout n h.2.1)
    have pm : ¬P m := fun h => out ⟨edge.1, h, diff⟩
    exact ⟨m, n, ⟨by rintro rfl; exact pm pg, by rintro rfl; exact bw.noGate edge hn.1,
      by rintro rfl; exact pm ph, by rintro rfl; exact pm pi, by rintro rfl; exact pm pj⟩,
      edge, hn.2.1, pm, by rintro rfl; exact hn.2.2 li, by rintro rfl; exact hn.2.2 rj⟩
  refine fork_count (P := P) bx bw s l.edge.1 r.edge.1 ij ih jh iw jw l.ne.symm r.ne.symm
    avoid avoid' pi pj ph (fun n hn pn => H.min.child hn (noout n pn)) ?_ first last ?_
  · intro a' b' c' ne ea eb pa pb
    obtain ⟨_, gate⟩ := ea.pair eb ne
    exact gate.both pa pb
  · rintro u₁ u₂ u₃ o₁ o₂ o₃ ⟨n₁, e₁, h₁⟩ ⟨n₂, e₂, h₂⟩ ⟨n₃, e₃, h₃⟩ n₁₂ n₁₃ n₂₃
    obtain ⟨_, q'⟩ := H.arm q
    have only := q'.single _ s.right
    have rew := only.rewrite q.1 (q.notOut H.mixed) fix (by
      left; obtain ⟨u, hu⟩ := ph; rw [funext hu]; exact .fixed u)
    have cut : ∀ m, Outside g w h i j m → (∃ n, C.Edge n m ∧ P n) →
        C.Bypass B (blank (C.restricted R) w) m := by
      rintro m no ⟨n, en, pn⟩
      exact en.bypass_blank fix pn no.2.1 (fun ed => no.2.2.1 (only m ed))
    have fixed : ∀ m ∈ C.gates, m ≠ w → P m → C.Bypass B (blank (C.restricted R) w) m := by
      rintro m hm mw ⟨u, hu⟩
      exact ⟨hm, by rw [blank_other mw, funext hu]; exact .fixed u⟩
    let S := ({u₁,u₂,u₃,g,w,h,i,j} : Finset (Node V))
    have low := H.stuck.bound (.inr rfl) fix size rew (S := S) (by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rintro m (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact cut _ o₁ ⟨_, e₁, h₁⟩
      · exact cut _ o₂ ⟨_, e₂, h₂⟩
      · exact cut _ o₃ ⟨_, e₃, h₃⟩
      · exact fixed _ p.1 gw pg
      · exact C.blank_bypass q.1 _ _
      · exact fixed _ s.1 s.right.ne.symm ph
      · exact fixed _ l.edge.1 iw pi
      · exact fixed _ r.edge.1 jw pj)
    have high : S.card ≤ ∑ m ∈ S, C.weight m := by
      simpa using Finset.sum_le_sum (s := S) (f := fun _ => 1) (g := C.weight)
        (fun m _ => C.weight_pos m)
    obtain ⟨a₁,b₁,c₁,d₁,f₁⟩ := o₁
    obtain ⟨a₂,b₂,c₂,d₂,f₂⟩ := o₂
    obtain ⟨a₃,b₃,c₃,d₃,f₃⟩ := o₃
    have count : S.card = 8 := by
      simp [S,n₁₂,n₁₃,n₂₃,a₁,b₁,c₁,d₁,f₁,a₂,b₂,c₂,d₂,f₂,a₃,b₃,c₃,d₃,f₃,gw,
        s.left.ne, s.right.ne, l.ne, r.ne, ij, ih.symm, jh.symm, iw.symm, jw.symm]
    omega

end ThreeSAT.Circuit
