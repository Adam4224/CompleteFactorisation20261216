module

public import BitTapeOrderGuardPorts

@[expose] public section

/-! Form two copies of the residue and modulus at the modulus width.
The outer coefficient records remain untouched. -/
namespace BitTape.Order.Guard
open BitTape.Order.Add (Port term)
open BitTape.Pick.Scalar (num)

def copyX := Block.copy (Sum.inl Port.x : Wide) aa (by decide)
def copyY := Block.copy (Sum.inl Port.y : Wide) nn (by decide)
def copyWidth := Block.copy (Sum.inl Port.y : Wide) gg (by decide)
def copyG := Block.copy nn gg (by decide)
def copyV := Block.copy aa vv (by decide)

def strip : Block Wide := Control.one (fun _ => fun
  | .inr .a | .inr .n | .inr .g => .pop
  | .inr .sign => .push (.bit false)
  | _ => .stay)

def prep := copyX.seq (copyY.seq (copyWidth.seq (strip.seq (pad.seq (copyG.seq copyV)))))

def inputs (a N : Nat) : Data := {x:=term (a:ℤ),y:=term (N:ℤ)}

def prepared (a N : Nat) : Data :=
  {inputs a N with a:=num N.size a,n:=num N.size N,g:=num N.size N,v:=num N.size a,s:=[.bit false]}

private theorem term_nat (a : Nat) : term (a:ℤ)=.bit false::Compact.bin a := by
  simp [term,Rect.Signed.tape,Rect.Signed.sign,Rect.nat,Compact.bin]

theorem prep_exec {a N : Nat} (ha : a<N) :
    prep.Exec (store (inputs a N)) (store (prepared a N)) (24*N.size+60) := by
  let m := inputs a N
  let a₁ := {m with a:=m.x}
  let a₂ := {a₁ with n:=m.y}
  let a₃ := {a₂ with g:=m.y}
  let a₄ := {a₃ with a:=Compact.bin a,n:=num N.size N,g:=Compact.bin N,s:=[.bit false]}
  let a₅ := {a₄ with a:=num N.size a,g:=[]}
  let a₆ := {a₅ with g:=num N.size N}
  have x : copyX.Exec (store m) (store a₁) (3*m.x.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by
      rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have y : copyY.Exec (store a₁) (store a₂) (3*m.y.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by
      rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have w : copyWidth.Exec (store a₂) (store a₃) (3*m.y.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by
      rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have s : strip.Exec (store a₃) (store a₄) 1 := by
    apply Control.exec
    have c : Compact.bin N=num N.size N := by simp [num,Mod.Update.low_eq,Compact.bin]
    rintro (i|i)
    · cases i <;> rfl
    · cases i <;> simp [store,a₃,a₄,a₂,a₁,m,inputs,term_nat,c,Cmd.act]
  have p : pad.Exec (store a₄) (store a₅) (5*N.size+10) := pad_exec ha a₄ rfl rfl
  have g : copyG.Exec (store a₅) (store a₆) (3*(num N.size N).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by
      rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have v : copyV.Exec (store a₆) (store (prepared a N)) (3*(num N.size a).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by
      rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  refine (x.seq (y.seq (w.seq (s.seq (p.seq (g.seq v)))))).mono ?_
  have sz := Nat.size_le_size ha.le
  simp only [m,inputs,Add.term_length,Int.natAbs_natCast,Mod.Update.num_length]
  omega

end BitTape.Order.Guard
