module
public import SequentialChoiceRouteLayout

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
open BitTime LocalRead
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- The input is the ordinary high-first index, possibly with leading
    zeros. Use the wiring itself as the length template; each bit tag
    consumes one input bit, plus one final bit for the seed position.
    This counts positions only, not their meaning in high-first order. -/
inductive Frame where
  | go (w rev : List Wire) (src dst : List Bool)
  | eof (rev : List Wire) (src dst : List Bool)
  | back (rev w : List Wire) (dst : List Bool)
  | halt (w : List Wire) (dst : List Bool)
  | reject (w rev : List Wire) (src dst : List Bool)

def Frame.live : Frame → Prop
  | .halt .. | .reject .. => False
  | _ => True

def frameStep : Frame → Frame
  | .go (.bit a::w) r (x::s) d => .go w (.bit a::r) s (x::d)
  | .go (.bit a::w) r [] d => .reject (.bit a::w) r [] d
  | .go (.mark a::w) r s d => .go w (.mark a::r) s d
  | .go (.turn::w) r s d => .go w (.turn::r) s d
  | .go [] r (x::s) d => .eof r s (x::d)
  | .go [] r [] d => .reject [] r [] d
  | .eof r [] d => .back r [] d
  | .eof r s d => .reject [] r s d
  | .back (a::r) w d => .back r (a::w) d
  | .back [] w d => .halt w d
  | pc => pc

def need : List Wire → ℕ
  | [] => 0
  | .bit _::w => need w + 1
  | .mark _::w | .turn::w => need w

private theorem wire_spec (sh : Shape) (rest : List Wire) :
    need (wire sh ++ rest) = span sh + need rest ∧
    (wire sh ++ rest).length = span sh + sh.length + rest.length := by
  have bits (a : Lane) (n : ℕ) (w : List Wire) :
      need (List.replicate n (.bit a) ++ w) = n+need w := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,List.cons_append,need,ih]; omega
  induction sh with
  | nil => simp [wire,span]
  | cons p sh ih =>
    obtain ⟨a,n⟩ := p
    have eq : wire ((a,n)::sh) ++ rest = List.replicate n (.bit a) ++ .mark a::(wire sh ++ rest) := by
      simp [wire,List.append_assoc]
    rw [eq,bits,need,List.length_append,List.length_replicate,List.length_cons,List.length_cons,
      show span ((a,n)::sh) = n+span sh from rfl]
    omega

theorem wiring_spec (N : ℕ) (l : List ℕ) : need (wires N l)+1 = indexBits N l ∧
    2*(wires N l).length+1 = routeTime N l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons t l ih =>
    let sh := layerShape N (2*t+23) (weightBits (bits N) l) (groups N^l.length)
    obtain ⟨h,e⟩ := wire_spec sh (.turn::wires N l)
    rw [need,show span sh = block N t l from layer_span N t l] at h
    rw [List.length_cons,show span sh = block N t l from layer_span N t l,
      show sh.length = groups N^l.length*(groups N+2) from layer_fields _ _ _ _] at e
    change need (wire sh ++ .turn::wires N l)+1 = _ ∧ 2*(wire sh ++ .turn::wires N l).length+1 = _
    rw [h,e,indexBits,routeTime,block]
    omega

private theorem scan_ok (w r : List Wire) (s d : List Bool) (h : s.length = need w + 1) :
    Path frameStep Frame.live (.go w r s d) (w.length+2)
      (.back (w.reverse ++ r) [] (s.reverse ++ d)) := by
  induction w generalizing s d r with
  | nil =>
    cases s with
    | nil => contradiction
    | cons x s =>
      simp [need] at h
      subst s; exact .more trivial (.more trivial (.nil _))
  | cons a w ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    cases a with
    | bit a =>
      cases s with
      | nil => simp [need] at h
      | cons x s =>
        rw [List.length_cons,need] at h
        rw [List.reverse_cons,List.append_assoc]
        exact .more trivial (ih (.bit a::r) s (x::d) (by omega))
    | mark a => exact .more trivial (ih (.mark a::r) s d h)
    | turn => exact .more trivial (ih (.turn::r) s d h)

private theorem back_ok (r w : List Wire) (s : List Bool) :
    Path frameStep Frame.live (.back r w s) (r.length+1) (.halt (r.reverse ++ w) s) := by
  induction r generalizing w with
  | nil => exact .more trivial (.nil _)
  | cons x r ih => rw [List.reverse_cons,List.append_assoc]; exact .more trivial (ih (x::w))

theorem frame_ok (N : ℕ) (l : List ℕ) (xs : List Bool) (h : xs.length = indexBits N l) :
    Path frameStep Frame.live (.go (wires N l) [] xs []) (routeTime N l+2)
      (.halt (wires N l) xs.reverse) := by
  let w := wires N l
  have p := scan_ok w [] xs [] (h.trans (wiring_spec N l).1.symm)
  have q := back_ok w.reverse [] xs.reverse
  rw [List.append_nil,List.append_nil] at p
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at q
  rw [← (wiring_spec N l).2,show 2*(wires N l).length+1+2 =
    (wires N l).length+2+((wires N l).length+1) by omega]
  exact p.trans q

private theorem scan_bad (w r : List Wire) (s d : List Bool) (h : s.length ≠ need w + 1) :
    ∃ t ≤ w.length+2, ∃ w' r' s' d', Path frameStep Frame.live (.go w r s d) t (.reject w' r' s' d') := by
  induction w generalizing s d r with
  | nil =>
    cases s with
    | nil => exact ⟨1,by decide,[],r,[],d,.more trivial (.nil _)⟩
    | cons x s =>
      cases s with
      | nil => exact (h rfl).elim
      | cons y s => exact ⟨2,by decide,[],r,y::s,x::d,.more trivial (.more trivial (.nil _))⟩
  | cons a w ih =>
    have next (z : Lane) (b : Bool) (s d : List Bool) (h : s.length ≠ need w + 1) :=
      ih (.bit z::r) s (b::d) h
    rw [List.length_cons]
    cases a with
    | bit a =>
      cases s with
      | nil => exact ⟨1,by omega,.bit a::w,r,[],d,.more trivial (.nil _)⟩
      | cons x s =>
        rw [List.length_cons,need] at h
        obtain ⟨t,le,v,q,y,z,p⟩ := next a x s d (by omega)
        exact ⟨t+1,by omega,v,q,y,z,.more trivial p⟩
    | mark a =>
      obtain ⟨t,le,v,q,y,z,p⟩ := ih (.mark a::r) s d h
      exact ⟨t+1,by omega,v,q,y,z,.more trivial p⟩
    | turn =>
      obtain ⟨t,le,v,q,y,z,p⟩ := ih (.turn::r) s d h
      exact ⟨t+1,by omega,v,q,y,z,.more trivial p⟩

/-- Too long is detected at the first excess bit; no scan of an
    arbitrarily long suffix is included or needed. -/
theorem frame_bad (N : ℕ) (l : List ℕ) (xs : List Bool) (h : xs.length ≠ indexBits N l) :
    ∃ t ≤ (wires N l).length+2, ∃ w r s d,
      Path frameStep Frame.live (.go (wires N l) [] xs []) t (.reject w r s d) :=
  scan_bad _ [] xs [] (by rw [(wiring_spec N l).1]; exact h)

#check wiring_spec
#print axioms wiring_spec
#check frame_ok
#print axioms frame_ok
#check frame_bad
#print axioms frame_bad
end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
