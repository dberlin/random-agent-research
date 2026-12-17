module
public import Labels
@[expose] public section
namespace BinaryBound
open scoped Classical

/-- The decoder receives the integer cut parameter, never a logarithm. -/
def top (k : ℕ) := 60*k
def cut (n k : ℕ) := n+22*k
def num (k u : ℕ) := 5^u * 22^(22*k+1)
def den (k u : ℕ) := 44^u * 19^(22*k+1)

def scaled (n k u : ℕ) :=
  4 * (u+1) * 4^u * volume (cut n k) n (u+1) * num k u / den k u

def limit (n k : ℕ) := scaled n k (top k) + 1

def pack (q z r : ℕ) := q*z+r

theorem unpack {q r : ℕ} (z : ℕ) (h : r < q) : pack q z r / q = z ∧ pack q z r % q = r := by
  have hq : 0<q := by omega
  unfold pack; rw [Nat.mul_add_div hq,Nat.div_eq_of_lt h,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt h]; exact ⟨rfl,rfl⟩

theorem packed {q r z a : ℕ} (h : r < q) (g : z < a) : pack q z r < q*a := by
  have t := Nat.mul_le_mul_left q g; rw [Nat.mul_succ] at t; unfold pack; omega

def start (p q i : ℕ) := (i*p+q-1)/q

theorem rounded {p q i w r : ℕ} (hp : 0<p) (hq : 0<q) (e : (r+1)*q ≤ w*p) :
    let z := start p q i + r
    i ≤ z*q/p ∧ z*q/p < i+w ∧ z*q < (i+w)*p := by
  dsimp only; rw [Nat.le_div_iff_mul_le hp,Nat.div_lt_iff_lt_mul hp,Nat.add_mul,Nat.add_mul]
  have t := Nat.div_add_mod (i*p+q-1) q
  have l := Nat.mod_lt (i*p+q-1) hq
  unfold start; rw [Nat.mul_comm _ q]; rw [Nat.succ_mul] at e; omega

theorem scaled_mono {n : ℕ} (h : 3 ≤ n) (k : ℕ) : Monotone (scaled n k) := by
  apply monotone_nat_of_le_succ
  intro u
  let A := 4*(u+1)*4^u*volume (cut n k) n (u+1)*num k u
  let B := 4*(u+1+1)*4^(u+1)*volume (cut n k) n (u+1+1)*num k (u+1)
  have x : 44*A ≤ B := by
    have m : 3 ≤ alphabet (cut n k) (n+(u+1)) := by unfold alphabet; omega
    have t := Nat.mul_le_mul (show u+1 ≤ u+1+1 by omega) m
    have v : 44*(u+1) ≤ 20*((u+1+1)*alphabet (cut n k) (n+(u+1))) := by omega
    have g := Nat.mul_le_mul_left (4*4^u*volume (cut n k) n (u+1)*num k u) v
    unfold A B volume num at *
    rw [Finset.prod_range_succ _ (u+1),pow_succ,pow_succ 5]; convert g using 1 <;> ring
  have eq : den k (u+1)=44*den k u := by unfold den; rw [pow_succ]; ring
  change A / den k u ≤ B / den k (u+1)
  rw [eq, Nat.le_div_iff_mul_le (by unfold den; positivity), Nat.mul_left_comm]
  exact le_trans (Nat.mul_le_mul_left 44 (Nat.div_mul_le_self _ _)) x

variable {n k d u : ℕ} {l : List (Step n)} {f x : Table n}

theorem less_limit (hn : 3 ≤ n) {z : ℕ} (e : u ≤ top k)
    (h : z*den k u < capacity (cut n k) n u * num k u) : z < limit n k := by
  apply Nat.lt_succ_of_le
  apply le_trans _ (scaled_mono hn k e)
  unfold scaled; rw [Nat.le_div_iff_mul_le (by unfold den; positivity)]
  apply le_trans h.le; apply Nat.mul_le_mul_right
  have t : overhead (cut n k) n u ≤ u+1 := by unfold overhead; split <;> omega
  have g := Nat.mul_le_mul (Nat.mul_le_mul_right (volume (cut n k) n (u+1)) (Nat.mul_le_mul_left 2 (cat_upper u))) t
  unfold capacity; convert g using 1; ring

/-- From the number of paid references and the number of misses we get
a tag interval at least as long as the entire legal tag list. -/
theorem room_tags {t : Shape} {H : List ℕ} {m : ℕ}
    (g : t.gates=u) (e : (38:ℚ)^(u+1)*(22/19:ℚ)^late (cut n k) H ≤ m) :
    (t.costs H n).all * den k u ≤ m * num k u := by
  have a := t.cost_bound H n; rw [g] at a
  have b := miss_bound H (cut n k) n u
  rw [max_eq_left (by unfold cut; omega)] at b
  have c : u+1 ≤ late (cut n k) H+(22*k+1)+miss H n u := by unfold cut at *; omega
  let q : ℚ := 22/19
  have h : q^(u+1) ≤ q^(late (cut n k) H+(22*k+1)+miss H n u) := pow_le_pow_right₀ (by norm_num [q]) c
  rw [pow_succ,pow_add,pow_add q (late ..)] at h
  have z : (5:ℚ)^u * (19/22)^miss H n u * q * (44^u * 19^(22*k+1)) ≤
      (38:ℚ)^(u+1)*q^late (cut n k) H * (5^u * 22^(22*k+1)) := by
    rw [show (19/22:ℚ)=q⁻¹ by norm_num [q],inv_pow,show (44:ℚ)=38*q by norm_num [q],mul_pow,
      show (22:ℚ)^(22*k+1)=19^(22*k+1)*q^(22*k+1) by rw [← mul_pow]; norm_num [q]]
    have qp : 0 < q := by norm_num [q]
    rw [pow_succ 38]; field_simp
    nlinarith only [h,show (0:ℚ) ≤ q^late (cut n k) H * q^(22*k+1)*q^miss H n u by positivity]
  have z' := (mul_le_mul_of_nonneg_right a (by positivity : (0:ℚ) ≤ 44^u * 19^(22*k+1))).trans
    (z.trans (mul_le_mul_of_nonneg_right e (by positivity)))
  unfold den num; exact_mod_cast z'

def primary (n : ℕ) : List (Table n) := List.ofFn fun i z => z i
@[simp] theorem primary_size (n) : (primary n).length=n := by simp [primary]
@[simp] theorem primary_mem (x : Table n) : x ∈ primary n ↔ x ∈ inputs n := by simp [primary,inputs]

def decodeAt (n k u z : ℕ) : Table n :=
  let a := unrank (cut n k) n u (z*den k u / num k u)
  let H := a.obj.scan n (List.replicate n 0)
  (a.obj.load H n (primary n) (z-start (num k u) (den k u) a.start)).1

theorem represent (hn : 3 ≤ n) (h : Best (inputs n) l f) (s : l.length ≤ top k)
    (j : x ∈ stock (inputs n) l) (out : ∃ b,f=flip b x) :
    ∃ u ≤ top k,∃ z < limit n k,decodeAt n k u z=x := by
  have down : Down l {z | z ∈ primary n} := by
    intro a u m; exact (h.fresh u ((primary_mem _).mp m)).elim
  obtain ⟨t,p,r⟩ := h.dfs (cut n k) down (fun y e => (primary_mem y).mpr e) (by simpa) j
  have g := r.faithful h primary_mem j out
  let name := serial n t.vals
  have v := serial_map g.unique n
  have e : (primary n).map name = List.replicate n 0 := by
    have z : ∀ y ∈ primary n,name y=0 := by
      intro y u; unfold name serial; rw [ite_eq_right]; intro w
      rw [← List.mem_toFinset,r.vals,cone_mem] at w; exact w.2 u
    rw [List.map_congr_left z,List.map_const',primary_size]
  have early : Early (cut n k) ((primary n).map name) := by
    rw [e]; intro i y _ m; have z := List.mem_of_getElem? m
    have a := (List.mem_replicate.mp z).2; unfold cut; omega
  obtain ⟨scan,mass⟩ := Drawing.scan r.ok v r.aligned early (.inl (primary_size _))
  change t.shape.scan n ((primary n).map name) = t.refs.map name at scan
  rw [e] at scan
  have code := r.code; rw [primary_size,← r.size] at code
  have su : t.vals.length ≤ top k := by
    have sub : t.vals.toFinset ⊆ (l.map Gate.value).toFinset := by
      intro y m; rw [List.mem_toFinset,← Drawing.map_steps,List.mem_map] at m
      obtain ⟨a,m,rfl⟩ := m
      obtain ⟨b,v,e,_⟩ := (g.sound _ m).actual
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,v,e⟩)
    have t := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup g.unique,List.toFinset_card_of_nodup h.nodup,List.length_map] at t
    exact t.trans s
  obtain ⟨i,hi,w⟩ := Drawing.cover h g name t _ n false r.ok v (fun _ e => e) (by simp)
  change i < (t.shape.costs (t.refs.map name) n).all at hi
  have slots := room_tags t.gates mass
  rw [← r.mass] at slots
  have dp : 0 < den k t.vals.length := by unfold den; positivity
  have rr := rounded (i:=p.start) (r:=i) (by unfold num; positivity) dp ((Nat.mul_le_mul_right _ hi).trans slots)
  let z := start (num k t.vals.length) (den k t.vals.length) p.start + i
  refine ⟨_,su,z,less_limit hn su (rr.2.2.trans_le (Nat.mul_le_mul_right _ code.fit)),?_⟩
  unfold decodeAt
  simp only [code.correct _ ⟨rr.1,rr.2.1⟩,r.obj,scan,z,Nat.add_sub_cancel_left,w,r.out]

/-- `q` is the radix of each header field (cut parameter and size). -/
def decode (n q z : ℕ) : Table n :=
  if z<2 then fun _ => decide (z=1) else
    let m := (z-2)/2
    flip (decide ((z-2)%2=1)) (decodeAt n (m%q) (m/q%q) (m/q/q))

def budget (n q k : ℕ) := 2+2*(q*(q*limit n k))

theorem cover (hn : 3 ≤ n) {s q : ℕ} (hs : s ≤ top k) (hq : top k < q) (h : Circuit s f) :
    ∃ z < budget n q k,decode n q z=f := by
  obtain ⟨l,ls,g⟩ := best_exists h
  rcases g.1.2 with ⟨b,rfl⟩|⟨b,x,j,e⟩
  · cases b
    · exact ⟨0,by unfold budget; omega,by simp [decode]⟩
    · exact ⟨1,by unfold budget; omega,by simp [decode]⟩
  obtain ⟨u,us,z,zs,eq⟩ := represent hn g (ls.trans hs) j ⟨b,e⟩
  have hk : k<q := by unfold top at hq; omega
  have hu := us.trans_lt hq
  let m := pack q (pack q z u) k
  let y := pack 2 m b.toNat
  have hb : b.toNat<2 := by cases b <;> decide
  have yb : y < 2*(q*(q*limit n k)) := packed hb (packed hk (packed hu zs))
  refine ⟨2+y,by unfold budget; omega,?_⟩
  rw [decode,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  simp only [y,(unpack m hb).1,(unpack m hb).2,m,(unpack _ hk).1,(unpack _ hk).2,
    (unpack _ hu).1,(unpack _ hu).2,eq]
  cases b <;> simpa using e.symm

#print axioms cover
end BinaryBound
