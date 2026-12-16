module

public import BitTapeOpenBootCode
public import BitTapeModMount

@[expose] public section

/-! Mount the deterministic opening header on the compact input ports.
Only the private copy of the packed index is consumed by the evaluator. -/
namespace BitTape.OpenBoot
open BitTape.Compact (Stack bin source setup)
open BitYBatch (size_pack)
open BitYFeasible (Small)

abbrev Wide := Stack ⊕ Unit

def wire : Link Pair.Port Wide where
  toSlot
    | .x => some (.inl .x)
    | .arg => some (.inr ())
    | .first => some (.inl .d)
    | .second => some (.inl .flag)
  fromSlot
    | .inl .x => some .x
    | .inl .d => some .first
    | .inl .flag => some .second
    | .inr _ => some .arg
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|i) j h
    · cases i <;> cases h <;> rfl
    · cases i; cases h; rfl

def copy := Block.copy (Sum.inl Stack.j : Wide) (.inr ()) Sum.inl_ne_inr
def inner := copy.seq (wire.subcall (Pair.block code))

def block : Block Stack := Mod.Mount.hide inner

def output (N k B f : ℕ) : Store Stack Cell :=
  setup (bin N) (bin (BitYBatch.pack k B)) (bin f) [] (TreeIO.tape (Opening.buffer k N [])) (bin 1)

def evaluated (N k B : ℕ) := Pair.cost N (BitYBatch.pack k B)
  (BitZGate.fuel code N (BitYBatch.pack k B) (visits N k)) (TreeIO.token (payload N k)) 1

def price (N k B : ℕ) := 3*(BitYBatch.pack k B).size+5+evaluated N k B

theorem exec (N k B f : ℕ) : block.Exec (source N (BitYBatch.pack k B) f) (output N k B f) (price N k B) := by
  let j := BitYBatch.pack k B
  let m := Block.fill Unit (source N j f)
  let s : Store Wide Cell := Sum.elim (source N j f) (fun _ => bin j)
  let z := Block.fill Unit (output N k B f)
  have boot : copy.Exec m s (3*(bin j).length+4) :=
    Block.copy_exec _ _ Sum.inl_ne_inr rfl rfl rfl (by
      rintro (i|i) h
      · rfl
      · cases i; exact (h rfl).elim)
  have run := Pair.exec (counted N k B)
  have use : (wire.subcall (Pair.block code)).Exec s z (evaluated N k B) := by
    apply wire.subrun run
    · intro i; cases i <;> rfl
    · intro i
      cases i <;> try rfl
      change bin (TreeIO.token (payload N k))=TreeIO.tape (payload N k)
      exact TreeIO.bin_token _
    · rintro (i|i) h
      · cases i <;> first | rfl | cases h
      · cases i; cases h
  apply Mod.Mount.hide_exec (P:=inner)
  refine (boot.seq use).mono ?_
  simp only [price,Compact.bin_len,j]
  omega

theorem paid (N k B f : ℕ) : block.Paid (source N (BitYBatch.pack k B) f) (output N k B f) (2*price N k B) :=
  (exec N k B f).paid

structure Args where
  N : ℕ
  k : ℕ
  B : ℕ

def len (s : Args) := s.N.size+s.k.size+s.B.size

theorem price_small : Small len (fun s => price s.N s.k s.B) := by
  have n : Small len (fun s => s.N.size) := Small.scale.mono fun s => by unfold len; omega
  have k : Small len (fun s => s.k.size) := Small.scale.mono fun s => by unfold len; omega
  have b : Small len (fun s => s.B.size) := Small.scale.mono fun s => by unfold len; omega
  have j : Small len (fun s => (BitYBatch.pack s.k s.B).size) := by
    simpa only [size_pack] using (((Small.const 2).mul k).add b).add (.const 2)
  have y : Small len (fun s => (BitYBatch.pack (BitYBatch.pack s.k s.B) 0).size) := by
    simpa only [size_pack (BitYBatch.pack _ _) 0, show (0:ℕ).size=0 from rfl,add_zero] using
      (((Small.const 2).mul j).add (.const 2))
  have width : Small len (fun s => TreeIO.width (payload s.N s.k)) :=
    (((Small.const 4).mul (n.add k)).add (.const 5)).mono fun s => width_bound s.N s.k
  have v : Small len (fun s => visits s.N s.k) :=
    ((((Small.const 16).mul (k.add (.const 1))).add ((Small.const 40).mul width)).add (.const 24))
  have floor := (((((Small.const (BitXCursor.Heap.mountOps code).length).add ((Small.const 9).mul n)).add
    ((Small.const 11).mul j)).add (.const 15)).add (.const 12)).add (.const 8)
  have fuel : Small len (fun s => BitZGate.fuel code s.N (BitYBatch.pack s.k s.B) (visits s.N s.k)) :=
    floor.add (((Small.const 93).mul v).add (.const 6))
  have out : Small len (fun s => (TreeIO.token (payload s.N s.k)).size) := by
    simpa only [TreeIO.size] using width
  have evaluation : Small len (fun s => evaluated s.N s.k s.B) :=
    Pair.price_small (N:=Args.N) (k:=fun s => BitYBatch.pack s.k s.B) (a:=fun s => TreeIO.token (payload s.N s.k))
      (b:=fun _ => 1) n y fuel out (.const _)
  exact (((Small.const 3).mul j).add (.const 5)).add evaluation

theorem uniform : ∃ d : ℕ, ∀ N k B, price N k B≤(N.size+k.size+B.size+2)^d := by
  obtain ⟨d,h⟩ := price_small
  exact ⟨d,fun N k B => h ⟨N,k,B⟩⟩

end BitTape.OpenBoot
#print axioms BitTape.OpenBoot.paid
