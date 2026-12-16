module

public import BitXHeapRAM

@[expose] public section

/-! Forward simulation at a fixed width. The concrete machine has binary
word registers, individually addressed bit cells, the same finite control,
and a width-limited output port. Neither initialization nor simulation
requires zeroed memory at unallocated addresses. -/
namespace BitXHeap
open BitEpochCostCutoff
set_option autoImplicit false

structure Port where
  digits : Word
  left : Word
  overflow : Bool

def port (w : ℕ) (o : Output) : Port := ⟨o.digits,encode w o.left,o.overflow⟩

def Port.push (o : Port) (b : Bool) : Port :=
  if isZero o.left then {o with overflow := true}
  else ⟨(b :: o.digits).take o.digits.length,dec o.left,o.overflow⟩

def Port.finish (o : Port) (x : Word) : Option ℕ :=
  if !o.overflow && verify x o.digits then some (value o.digits) else none

theorem zero_encode {w n : ℕ} (h : n < 2^w) : isZero (encode w n) = true ↔ n = 0 := by
  rw [isZero_eq,value_encode h]

theorem port_push {w : ℕ} {o : Output} (h : o.left < 2^w) (b : Bool) :
    (port w o).push b = port w (o.push b) := by
  cases e : o.left with
  | zero =>
    rw [e] at h
    simp [Port.push, port, Output.push, e, zero_encode h]
  | succ n =>
    rw [e] at h
    simp [Port.push, port, Output.push, e, zero_encode h, dec_encode h]

abbrev Physical (r l : ℕ) := Bank r l Word RAM Port

def physical (w : ℕ) : Ops Word RAM Port where
  null := encode w 0
  succ := inc
  eq x y := decide (x = y)
  load := load w
  save := save w
  blank b := port w (Output.blank b)
  emit := Port.push
  finish := Port.finish

variable {r l w : ℕ} {s : State r l} {u : Physical r l} {N : ℕ}

def encoded (w : ℕ) (s : State r l) (m : RAM) : Physical r l :=
  ⟨s.pc,s.bits,fun i => encode w (s.ptr i),encode w s.top,m,s.input,port w s.out⟩

def Sim (w : ℕ) (s : State r l) (u : Physical r l) : Prop :=
  Represents w u.mem s.top s.mem ∧ u = encoded w s u.mem

theorem installed {m : RAM} {t : ℕ} {h : Heap} (rep : Represents w m t h)
    (x : Word) (room : t + x.length < 2^w) :
    let a := install logical h t x
    let b := install (physical w) m (encode w t) x
    b.1 = encode w a.1 ∧ b.2.1 = encode w a.2.1 ∧ a.2.1 = t + x.length ∧
      Represents w b.2.2 a.2.1 a.2.2 := by
  induction x with
  | nil => exact ⟨rfl,rfl,rfl,rep⟩
  | cons d x ih =>
    rw [List.length_cons] at room
    obtain ⟨root,tail,sz,next⟩ := ih (by omega)
    let a := install logical h t x
    have ht : a.2.1 + 1 < 2^w := by unfold a; rw [sz]; omega
    let n : Node ℕ := ⟨d,fun side => if side then 0 else a.1⟩
    have same : (⟨d,fun side => if side then (physical w).null else encode w a.1⟩ : Node Word) =
        coded w n := by
      unfold coded n
      congr 1
      funext side
      cases side <;> rfl
    simp only [install, List.length_cons, root, tail]
    have inc' : (physical w).succ (encode w a.2.1) = encode w (logical.succ a.2.1) := inc_encode ht
    rw [inc',same]
    exact ⟨rfl,rfl,congrArg Nat.succ sz,next.succ ht n⟩

def init (w : ℕ) (P : Program r l) (N k : ℕ) (m : RAM) : Physical r l :=
  boot (physical w) m P (encode N.size N) (encode k.size k)

theorem start_sim (P : Program r l) (N k : ℕ) (m : RAM) (room : N.size + k.size < 2^w) :
    Sim w (start P N k) (init w P N k m) := by
  let zero := logical.save (fun _ => logical.empty) logical.null logical.empty
  let mz := (physical w).save m (physical w).null (physical w).empty
  have rep : Represents w mz 0 zero := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    have z : zero 0 = logical.empty := by simp [zero, logical]
    rw [z]
    exact load_save w m (encode w 0) logical.empty
  obtain ⟨xn,xt,xe,xm⟩ := installed rep (encode N.size N) (by simp; omega)
  obtain ⟨yn,yt,_,ym⟩ := installed xm (encode k.size k) (by rw [xe]; simpa)
  refine ⟨?_,?_⟩
  · simp only [init,start,boot]
    change Represents _ (install (physical w) _ (install (physical w) mz (encode w 0)
      (encode N.size N)).2.1 _).2.2 _ _
    rw [xt]
    exact ym
  · simp only [init,start,boot,encoded]
    change (⟨P.entry,_,_,_,_,_,_⟩ : Physical r l) = _
    simp only [show (physical w).null = encode w 0 from rfl, show logical.null = 0 from rfl]
    unfold mz zero at xn xt yn yt
    simp only [show (physical w).null = encode w 0 from rfl, show logical.null = 0 from rfl]
      at xn xt yn yt
    rw [xt,xn,yn,yt]
    congr 1
    funext i
    split
    · rfl
    · split <;> rfl

theorem encoded_update {ι : Type} [DecidableEq ι] (w : ℕ) (f : ι → ℕ) (i : ι) (a : ℕ) :
    Function.update (fun j => encode w (f j)) i (encode w a) =
    (fun j => encode w (Function.update f i a j)) := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem eq_encode {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    (physical w).eq (encode w a) (encode w b) = logical.eq a b := by
  have iff : encode w a = encode w b ↔ a = b :=
    ⟨fun e => by rw [←value_encode ha, ←value_encode hb,e], fun e => by rw [e]⟩
  simp [physical,logical,iff]

theorem store_sim {m : RAM} {h : Heap} {t a : ℕ} (rep : Represents w m t h)
    (cap : t < 2^w) (ha : a ≤ t) (n : Node ℕ) :
    Represents w ((physical w).store m (encode w a) (coded w n)) t (logical.store h a n) := by
  have z : (physical w).null = encode w 0 := rfl
  rw [Ops.store,z,eq_encode (ha.trans_lt cap) (by positivity),Ops.store]
  change Represents _ (if logical.eq a 0 then _ else _) _ (if logical.eq a 0 then _ else _)
  split
  · exact rep
  · exact rep.save (ha.trans_lt cap) cap n

theorem Sim.pc (h : Sim w s u) (i : Fin l) :
    Sim w {s with pc := i} {u with pc := i} := by
  rw [h.2]
  exact ⟨h.1,rfl⟩

theorem Sim.bits (h : Sim w s u) (b : Fin r → Bool) :
    Sim w {s with bits := b} {u with bits := b} := by
  rw [h.2]
  exact ⟨h.1,rfl⟩

theorem Sim.act (h : Sim w s u) (v : Valid s N)
    (room : s.top + 1 < 2^w) (input : N.size < 2^w) (a : Act r) :
    Sim w (applyAct logical s a) (applyAct (physical w) u a) := by
  have cap : s.top < 2^w := by omega
  have left : s.out.left < 2^w := v.out.2.trans_lt (by rw [v.input,encode_length]; exact input)
  rw [h.2]
  cases a with
  | skip | set | copy => exact ⟨h.1,rfl⟩
  | move i j =>
    simp only [applyAct,encoded,encoded_update]
    exact ⟨h.1,rfl⟩
  | clear i =>
    simp only [applyAct,encoded,show (physical w).null = encode w 0 from rfl,encoded_update]
    exact ⟨h.1,rfl⟩
  | fresh i =>
    have e : (physical w).succ (encode w s.top) = encode w (s.top+1) := inc_encode room
    simp only [applyAct,encoded,e,encoded_update]
    exact ⟨h.1.succ room logical.empty,rfl⟩
  | peek i j =>
    simp only [applyAct,encoded,show (physical w).load = load w from rfl,h.1 _ (v.ptr j)]
    exact ⟨h.1,rfl⟩
  | poke i j =>
    simp only [applyAct,encoded,show (physical w).load = load w from rfl,h.1 _ (v.ptr i)]
    exact ⟨store_sim h.1 cap (v.ptr i) {s.mem (s.ptr i) with bit := s.bits j},rfl⟩
  | follow i j side =>
    simp only [applyAct,encoded,show (physical w).load = load w from rfl,h.1 _ (v.ptr j),
      coded,encoded_update]
    exact ⟨h.1,rfl⟩
  | link i j side =>
    simp only [applyAct,encoded,show (physical w).load = load w from rfl,h.1 _ (v.ptr i),
      coded,encoded_update]
    exact ⟨store_sim h.1 cap (v.ptr i) {s.mem (s.ptr i) with
      link := Function.update (s.mem (s.ptr i)).link side (s.ptr j)},rfl⟩
  | emit i =>
    simp only [applyAct,encoded,show (physical w).emit = Port.push from rfl,port_push left]
    exact ⟨h.1,rfl⟩

def next (w : ℕ) (P : Program r l) (u : Physical r l) : Instruction (Physical r l) ℕ :=
  dispatch (physical w) u (P.code u.pc)

/-- A draw has *both* required successors. Its actual successor is selected
only after the counter has been checked and decremented. -/
def Matches (w : ℕ) :
    Instruction (State r l) ℕ → Instruction (Physical r l) ℕ → Prop
  | .halt a, .halt b => a = b
  | .work _ s, .work _ u => Sim w s u
  | .fair _ s t, .fair _ u v => Sim w s u ∧ Sim w t v
  | _,_ => False

theorem Sim.step (h : Sim w s u) (v : Valid s N)
    (room : s.top + 1 < 2^w) (input : N.size < 2^w) (P : Program r l) :
    Matches w (BitXHeap.step P s) (next w P u) := by
  have pc : u.pc = s.pc := by rw [h.2]; rfl
  have bits : u.bits = s.bits := by rw [h.2]; rfl
  have ptr : ∀ i, u.ptr i = encode w (s.ptr i) := by rw [h.2]; intro i; rfl
  have low : ∀ i, s.ptr i < 2^w := fun i => (v.ptr i).trans_lt (by omega)
  rw [BitXHeap.step,next,pc]
  cases P.code s.pc with
  | fail => rfl
  | answer => rw [h.2]; rfl
  | act a j => exact (h.pc j).act (v.pc j) room input a
  | test i z o =>
    simp only [dispatch,bits]
    exact (h.pc (if s.bits i then o else z)).bits s.bits
  | equal i j n y =>
    simp only [dispatch,ptr,eq_encode (low i) (low j)]
    exact h.pc _
  | draw i j =>
    simp only [dispatch,bits]
    exact ⟨(h.pc j).bits _,(h.pc j).bits _⟩

end BitXHeap
