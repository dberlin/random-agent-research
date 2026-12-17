module
public import Challenge
@[expose] public section
noncomputable section
namespace Public
open Filter
variable {C : CircuitSAT} (F : Solver C) (c : ℕ) {n : ℕ}

abbrev Rival (C : CircuitSAT) (n : ℕ) := ∀ x : Word n, Law (Answer C x)

def profile (D : Law (Word n)) (H : Rival C n) := D.map (fun x => score F x (H x))

def Joint (G : Sampler) (B : Finder C) (m : ℕ) :=
  (G m).avg fun x => (B m x).avg fun w => (F.play m x).avg fun v => ind (w.isSome && !v.isSome)

theorem joint_eq (G : Sampler) (B : Finder C) (m : ℕ) :
    Joint F G B m = (G m).avg (fun x => success (B m x)*(1-F.rate x)) := by
  apply Law.congr; intro x
  simp only [ind_and,ind_not, Law.scale,Law.compl]
  rw [mul_comm,success,chance, ← Law.scale]; apply Law.congr; intro w; exact mul_comm _ _

def publicTrial (a : ℕ) (G : Sampler) (H : Finder C) (m : ℕ) : Law (Option (Word m)) :=
  (G m).bind fun x => (test (F.play m x) Option.isSome (screening c a m) (3*cap c m/2)).bind
    fun b => (H m x).map fun w => if b && w.isSome then some x else none

def sample (a : ℕ) (G : Sampler) (H : Finder C) : Sampler := fun m =>
  (retries (publicTrial F c a G H m) (attempts c a m)).map fun x => x.getD (C.dummy m ())

def recover (a : ℕ) (H : Finder C) : Finder C := fun m x => retries (H m x) (attempts c a m)

/-- Ordered rejection sampling, allowing an arbitrary nonnegative payoff on exhaustion. -/
theorem sampler_value {A} (D : Law (Option A)) (pay : A → ℚ) (x : A) (hx : 0 ≤ pay x) (r : ℕ) :
    Screen.retry (success D) (D.avg (fun w => ((w.map pay).getD 0))) r ≤
      (retries D r).avg (fun w => pay (w.getD x)) := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    rw [Screen.retry,retries]
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (chance1 _ _))) _)
    unfold chance
    rw [← D.compl,mul_comm (D.avg _) ((retries D r).avg _),← D.scale,← D.add]
    apply D.mono; intro w; cases w <;> simp [Law.pure,ind]

theorem trial_avg (a : ℕ) (G : Sampler) (H : Finder C) (m : ℕ) (hm : 0 < m)
    (pay : Word m → ℚ) :
    (publicTrial F c a G H m).avg (fun w => (w.map pay).getD 0) =
      (G m).avg (fun x => (empirical (Menu.cap_pos c m hm) (filter_precision c a hm).1
        (filter_precision c a hm).2.1).a (score F x (H m x)) * pay x) := by
  apply (G m).congr; intro x
  simp only [test_eq]
  let z := score F x (H m x)
  let T := z.bias.decision (screening c a m) (3*cap c m/2)
  change T.avg _ = z.h * T.mass true * pay x
  rw [mul_right_comm,Law.mass,← T.scale]
  apply T.congr; intro b; cases b with
  | false => simp [Law.map,Law.bind,Law.pure,Law.const]
  | true =>
    change (H m x).avg _ = success (H m x) * pay x * _
    rw [show (if true = true then (1:ℚ) else 0) = 1 by simp,mul_one,mul_comm,success,chance,← Law.scale]
    apply Law.congr; intro w; cases w <;> simp [Law.pure,ind]

theorem public_filter (a : ℕ) (G : Sampler) (H : Finder C) {m} (hm : 0 < m)
    (loud : tol c a m ≤ risk (cap c m) (profile F (G m) (H m))) :
    1 - 1/(m:ℚ)^c ≤ Joint F (sample F c a G H) (recover c a H) m := by
  obtain ⟨l,p,e,r,b⟩ := filter_precision c a hm
  have dp := Menu.cap_pos c m hm
  let S := empirical dp l p
  let D := profile F (G m) (H m)
  let T := publicTrial F c a G H m
  let pay := fun x : Word m => success (recover c a H m x) * (1 - F.rate x)
  have pos (x) : 0 ≤ pay x := mul_nonneg (chance0 _ _) (sub_nonneg.mpr (chance1 _ _))
  have ac : success T = D.avg S.a := by
    calc
      _ = T.avg (fun w => (w.map (fun _ => (1:ℚ))).getD 0) := by apply Law.congr; intro w; cases w <;> rfl
      _ = _ := by rw [trial_avg F c a G H m hm]; simp only [mul_one]; rfl
  have win : T.avg (fun w => (w.map pay).getD 0) = D.avg (S.win (attempts c a m)) := by
    rw [trial_avg F c a G H m hm]
    apply (G m).congr; intro x
    unfold pay recover; rw [retries_eq]; rfl
  have amp := S.amplify D dp (cap_small c hm) e r (b.trans (mul_le_mul_of_nonneg_left loud dp.le))
  rw [show 4 * cap c m = 1/(m:ℚ)^c by unfold cap; rw [div_mul_eq_div_div]; ring,
    Screen.boosted,← ac,← win] at amp
  rw [joint_eq]
  exact amp.trans (sampler_value T pay (C.dummy m ()) (pos _) _)

def intermediate (n : ℕ) := (depthClock n).bind (walk (playBit F c n))

def inner (a : Probe) (n : ℕ) := (intermediate F c n).bind fun p =>
  (draw F c n (origin p a)).map (instanceOf (C := C))

def outer (a : Probe) (n : ℕ) := (intermediate F c n).bind fun p =>
  (coinLaw (Rows F c n)).map (paper F c (dest p a))

def revertProbe (a : Probe) (p : Prefix) := match a with
  | .same | .look => p
  | .left | .right => p.tail

theorem revert_dest (a : Probe) (p : Prefix) : revertProbe a (dest p a) = origin p a := by
  cases a <;> rfl

def attempt {m} (y : Word m) (v : Option (Word m)) : Answer C y := v.bind (verified y)

def recycle (a : Probe) (n : ℕ) : Rival C (q F c n) := fun y =>
  (draw F c n (revertProbe a (C.header _ y))).map fun w => attempt y (w.map ((image F c).pack n))

def leaves (n : ℕ) := (walk (playBit F c n) (2*n)).map (leafWord n)

theorem keep_fits {p} (hp : List.length p < 2*n) (a : Probe) (z : Pair n)
    (hf : fits (origin p a) z) (hk : keep p a (some z)) : fits (dest p a) z := by
  cases a with
  | same | look => exact hf
  | left =>
    have e : nextBit p z = false := of_decide_eq_true (Bool.and_eq_true_iff.mp hk).2
    simpa only [dest,e] using fits_step hp (z := z) hf
  | right =>
    have e : nextBit p z = true := of_decide_eq_true (Bool.and_eq_true_iff.mp hk).2
    simpa only [dest,e] using fits_step hp (z := z) hf

theorem reuse_lower (hs : (image F c).start ≤ n) {p : Prefix} (hp : p.length < 2*n)
    (a : Probe) (r : Rows F c n) : (target F c p a r).score.h ≤
      success (recycle F c a n (paper F c (dest p a) r)) := by
  have hd : (dest p a).length ≤ 2*n := by cases a <;> simp [dest] <;> omega
  have header := (image F c).visible n hs (dest p a) hd r
  change C.header _ (paper F c (dest p a) r) = dest p a at header
  unfold recycle; rw [header,revert_dest]
  apply (coinLaw (Rows F c n)).mono; intro s
  apply source_rule F c hs s
  · simp [Law.pure,transient,keep,ind,attempt]
  · intro z hv hf _
    change ind (transient F c p a r (some z)) ≤ ind (verified (C := C)
      (paper F c (dest p a) r) ((image F c).pack n z)).isSome
    rw [verified_some]; by_cases t : transient F c p a r (some z) = true
    · have k := Bool.and_eq_true_iff.mp t
      have hd' := keep_fits hp a z hf k.1
      have hm : misses F z.1 r := k.2
      have yes := ((image F c).semantics n hs (dest p a) hd r ((image F c).pack n z)).mpr
        (by rw [(image F c).roundtrip n hs]; simp [body,hv,hd',hm])
      rw [t]; exact le_of_eq (congrArg ind yes.symm)
    · simpa [ind,t] using ind0 (C.V _ (paper F c (dest p a) r, (image F c).pack n z))

theorem walk_mono (P : Policy) (i : ℕ) (f g : Prefix → ℚ)
    (h : ∀ p : Prefix, p.length = i → f p ≤ g p) : (walk P i).avg f ≤ (walk P i).avg g := by
  induction i generalizing f g with
  | zero => exact h [] rfl
  | succ i ih =>
    rw [walk]; apply ih; intro p hp
    apply (P p).mono; intro b; exact h _ (by simp [hp])

theorem outer_bound (h : Good F c n) (a : Probe) :
    risk (cap c (q F c n)) ((stage F c n h).pool ((stage F c n h).dst a)) ≤
    risk (cap c (q F c n)) (profile F (outer F c a n) (recycle F c a n)) := by
  apply (coinLaw (Fin (2^(n.log2+2)))).mono; intro i
  let j := if i.val < 2*n then i.val else 0
  have hj : j < 2*n := by have := h.2.1; unfold j; split <;> omega
  apply walk_mono (playBit F c n) j; intro p hp
  apply (coinLaw (Rows F c n)).mono; intro r
  change exposed _ (target F c p a r).score ≤ exposed _ (score F (paper F c (dest p a) r) _)
  have h' : p.length < 2*n := by omega
  have hd : (dest p a).length ≤ 2*n := by cases a <;> simp [dest] <;> omega
  have eq : (target F c p a r).score.s = F.rate (paper F c (dest p a) r) := source_value F c _ hd _
  unfold exposed; rw [eq]; unfold score; simp only
  split; exact reuse_lower F c h.1 h' a r; exact le_rfl

#print axioms public_filter
#print axioms outer_bound
end Public
