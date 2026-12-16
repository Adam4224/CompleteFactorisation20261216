module

public import BitTapeDivideCore

@[expose] public section

/-! Convert the two true lengths into a shift count and a dividend
position. Saturating subtraction also handles a dividend of low degree. -/
namespace BitTape.Divide.Counter
open SparseRecoveryCodec (PolyTape degree?)
open SparseRecoveryEuclid (trim)
open SparseRecoveryDivision (steps)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

inductive PC where
  | clear | begin | subtract | remaining | position | restore | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.clear,.begin,.subtract,.remaining,.position,.restore,.done},by intro i;cases i <;> simp⟩

def rule : Rule Stack Cell PC
  | .clear,h =>
    match h (.inl .sel),h (.inl .c),h (.inl .t) with
    | none,none,none => (.begin,idle)
    | _,_,_ => (.clear,act fun
        | .sel | .c | .t => .pop
        | _ => .stay)
  | .begin,_ => (.subtract,act fun
      | .high => .pop
      | _ => .stay)
  | .subtract,h =>
    match h (.inl .high) with
    | none => (.remaining,idle)
    | some _ => (.subtract,act fun
      | .high | .count => .pop
      | .tmp => .push .mark
      | _ => .stay)
  | .remaining,h =>
    match h (.inl .count) with
    | none => (.position,idle)
    | some _ => (.remaining,act fun
      | .count => .pop
      | .tmp | .save => .push .mark
      | _ => .stay)
  | .position,h =>
    match h (.inl .tmp) with
    | none => (.restore,idle)
    | some _ => (.position,act fun
      | .tmp => .pop
      | .high => .push .mark
      | _ => .stay)
  | .restore,h =>
    match h (.inl .save) with
    | none => (.done,idle)
    | some _ => (.restore,act fun
      | .save => .pop
      | .count => .push .mark
      | _ => .stay)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl
abbrev Run := Runs rule

def scratch (m : Mem) (x y z : L) := bank {m with sel:=x,c:=y,t:=z}

theorem clear (m : Mem) (x y z : L) :
    Run .clear (scratch m x y z) .begin (scratch m [] [] []) (x.length+y.length+z.length+1) := by
  by_cases eq : x=[] ∧ y=[] ∧ z=[]
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have step : Run .clear (scratch m x y z) .clear (scratch m x.tail y.tail z.tail) 1 := by
    apply Runs.one
    · cases x <;> cases y <;> cases z <;> first | rfl | contradiction
    · intro i
      have cmd : (rule .clear (peek (scratch m x y z))).2 = act (fun
          | .sel | .c | .t => .pop
          | _ => .stay) := by
        cases x <;> cases y <;> cases z <;> first | rfl | simp at eq
      rw [cmd]
      rcases i with i|i <;> cases i <;> rfl
  have lt : x.tail.length+y.tail.length+z.tail.length < x.length+y.length+z.length := by
    simp only [List.length_tail]
    simp only [←List.length_eq_zero_iff] at eq
    omega
  exact (step.trans (clear m x.tail y.tail z.tail)).mono (by omega)
termination_by x.length+y.length+z.length

def st (m : Mem) (c h t s : ℕ) :=
  bank {m with count:=marks c,high:=marks h,tmp:=marks t,save:=marks s,sel:=[],c:=[],t:=[]}

theorem subtract (m : Mem) (a d t : ℕ) :
    Run .subtract (st m a d t 0) .remaining (st m (a-d) 0 (t+d) 0) (d+1) := by
  induction d generalizing a t with
  | zero => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | succ d ih =>
    have h : Run .subtract (st m a (d+1) t 0) .subtract (st m (a-1) d (t+1) 0) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> first | rfl | (cases a <;> rfl))
    rw [show a-(d+1)=a-1-d by omega,show t+(d+1)=t+1+d by omega]
    exact (h.trans (ih (a-1) (t+1))).mono (by omega)

theorem remaining (m : Mem) (a t s : ℕ) :
    Run .remaining (st m a 0 t s) .position (st m 0 0 (t+a) (s+a)) (a+1) := by
  induction a generalizing t s with
  | zero => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | succ a ih =>
    have h : Run .remaining (st m (a+1) 0 t s) .remaining (st m a 0 (t+1) (s+1)) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [show t+(a+1)=t+1+a by omega,show s+(a+1)=s+1+a by omega]
    exact (h.trans (ih (t+1) (s+1))).mono (by omega)

theorem position (m : Mem) (h t s : ℕ) :
    Run .position (st m 0 h t s) .restore (st m 0 (h+t) 0 s) (t+1) := by
  induction t generalizing h with
  | zero => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | succ t ih =>
    have x : Run .position (st m 0 h (t+1) s) .position (st m 0 (h+1) t s) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [show h+(t+1)=h+1+t by omega]
    exact (x.trans (ih (h+1))).mono (by omega)

theorem restore (m : Mem) (c h s : ℕ) :
    Run .restore (st m c h 0 s) .done (st m (c+s) h 0 0) (s+1) := by
  induction s generalizing c with
  | zero => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | succ s ih =>
    have x : Run .restore (st m c h 0 (s+1)) .restore (st m (c+1) h 0 s) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [show c+(s+1)=c+1+s by omega]
    exact (x.trans (ih (c+1))).mono (by omega)

theorem run (m : Mem) (x y z : L) (a d : ℕ) :
    Run .clear
      (bank {m with sel:=x,c:=y,t:=z,count:=marks a,high:=marks (d+1),tmp:=[],save:=[]})
      .done (st m (a-d) (d+(a-d)) 0 0) (x.length+y.length+z.length+4*(a+d)+6) := by
  let m' := {m with count:=marks a,high:=marks (d+1),tmp:=[],save:=[]}
  have h : Run .begin (scratch m' [] [] []) .subtract (st m a d 0 0) 1 :=
    .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have b := subtract m a d 0
  have t := remaining m (a-d) d 0
  have p := position m 0 (d+(a-d)) (a-d)
  have l := restore m 0 (d+(a-d)) (a-d)
  simp only [Nat.zero_add] at b t p l
  exact ((((((clear m' x y z).trans h).trans b).trans t).trans p).trans l).mono (by omega)

theorem shifts {k : ℕ} (a : PolyTape k) (d : ℕ) : (trim a).length-d = steps a d := by
  cases ha : degree? a with
  | none => simp [steps,trim,ha]
  | some e => rw [Degree.length_trim ha,steps,ha]

end BitTape.Divide.Counter
#print axioms BitTape.Divide.Counter.run
