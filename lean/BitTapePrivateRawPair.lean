module

public import BitTapePrivateQuery
public import BitTapeDrawSubcall

@[expose] public section

/-! In a fair subroutine, the internal tapes have no external names.
Static relabeling introduces no stack moves or fair draws. -/
namespace BitTape.Private
variable {I A J : Type}

def hidePorts : Ports ((I ⊕ A) ⊕ J) (I ⊕ (A ⊕ J)) where
  slot
    | .inl (.inl i) => .inl i
    | .inl (.inr a) => .inr (.inl a)
    | .inr j => .inr (.inr j)
  owner
    | .inl i => some (.inl (.inl i))
    | .inr (.inl a) => some (.inl (.inr a))
    | .inr (.inr j) => some (.inr j)
  own := by rintro ((i|a)|j) <;> rfl
  unique := by rintro (i|(a|j)) t h <;> cases h <;> rfl

def hide [Fintype A] (P : Draw.Block (I ⊕ A)) : Draw.Block I where
  Aux := A ⊕ P.Aux
  PC := P.PC
  rule := Draw.wire hidePorts P.rule
  start := P.start
  done := P.done
  stopped := Draw.wire_stopped hidePorts P.stopped

theorem hide_exec [Fintype A] {P : Draw.Block (I ⊕ A)} {m s : Store I Cell} {n : ℕ} {u : List Bool}
    (h : P.Exec (Block.fill A m) (Block.fill A s) u n) : (hide P).Exec m s u n := by
  have put (v : Store I Cell) :
      hidePorts.put (fun _ => []) (Block.fill P.Aux (Block.fill A v)) = Block.fill (A ⊕ P.Aux) v := by
    funext j
    rcases j with j|(j|j) <;> rfl
  have h' := h.wire hidePorts (fun _ => [])
  rwa [put,put] at h'

end BitTape.Private

/-! A local deterministic decoder returning two ordinary low-first binary
strings. The token tape is preserved and the second binary argument consumed. -/
namespace BitTape.Private.RawPair
open BitXCode (T num)
open BitYCost (Call Within)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open TreeIO (tape width token)
set_option maxHeartbeats 1600000

def boot (p : T) : T := .app (.literal p)
  (.mk (.fst (.app (.literal (.pair TreeIO.parse .nil)) (.fst .env))) (.fst (.snd .env)))

def block (p : T) := Pair.block (boot p)
def visits (x : T) (n : ℕ) := 40*width x+n+20

def price (p x : T) (k a b n : ℕ) :=
  Pair.cost (token x) k (BitZGate.fuel (boot p) (token x) k (visits x n)) a b

theorem run {p x : T} {k a b n : ℕ} (h : Call p (.pair x (num k)) (.pair (num a) (num b)) n) :
    (block p).Exec (setup (tape x) (bin k) [] []) (setup (tape x) [] (bin a) (bin b)) (price p x k a b n) := by
  let e := BitXCursor.Heap.inputCode (token x) k []
  have a₀ : Within (.fst .env) e (num (token x)) 2 := Within.env.left
  rw [TreeIO.number] at a₀
  have k₀ : Within (.fst (.snd .env)) e (num k) 3 := Within.env.right.left
  have v := TreeIO.reads x [] .nil
  rw [List.append_nil] at v
  have body : Within (boot p) e (.pair (num a) (num b)) (visits x n) :=
    (h.run Within.literal (Within.mk (Within.app Within.literal a₀ v).left k₀)).mono (by unfold visits;omega)
  have h := Pair.exec body
  simp only [Pair.input,Pair.output,TreeIO.bin_token] at h
  unfold block price
  exact h

end BitTape.Private.RawPair

namespace BitTape.Private
open BitTape.Pair (Port)

/-- Static four-port wiring. -/
def link {I : Type} [DecidableEq I] (f : Port → I) (inj : Function.Injective f) : Link Port I where
  toSlot i := some (f i)
  fromSlot j := if j=f .x then some .x else if j=f .arg then some .arg
    else if j=f .first then some .first else if j=f .second then some .second else none
  forward := by
    intro i j e
    cases e
    cases i <;> simp only [ite_eq_left rfl]
    all_goals repeat' first | rw [ite_eq_right (fun e=>Port.noConfusion (inj e))] | rfl
  backward := by
    intro j i e
    split_ifs at e with h h₁ h₂ h₃
    all_goals first | cases e; exact congrArg some h.symm | cases e; exact congrArg some h₁.symm |
      cases e; exact congrArg some h₂.symm | cases e; exact congrArg some h₃.symm | cases e

@[simp] theorem link_get {I : Type} [DecidableEq I] (f : Port→I) (inj : Function.Injective f)
    (s : Store I Cell) (i : Port) : (link f inj).get s i = s (f i) := rfl

theorem link_none {I : Type} [DecidableEq I] (f : Port→I) (inj : Function.Injective f)
    {i : I} (e : (link f inj).fromSlot i=none) : ∀ p, i≠f p := by
  intro p e₁
  subst i
  have h := (link f inj).forward p (f p) rfl
  rw [e] at h
  cases h

namespace Clear
variable {I : Type} [DecidableEq I]

def done (is : List I) (s : Store I Cell) : Store I Cell := fun i=>if i∈is then [] else s i

def execCost (is : List I) (s : Store I Cell) := (is.map (fun i=>(s i).length+3)).sum+1

def block : List I→Block I
  | []=>Order.Control.one (fun _ _=>.stay)
  | i::is=>(Block.clear i).seq (block is)

theorem run (is : List I) (s : Store I Cell) : (block is).Exec s (done is s) (execCost is s) := by
  induction is generalizing s with
  | nil => exact Order.Control.exec _ _ _ (by intro i; simp [done,Cmd.act])
  | cons i is ih =>
    let t := done [i] s
    have a : (Block.clear i).Exec s t ((s i).length+2) :=
      Block.clear_exec _ rfl (by simp [t,done]) (by intro j e; simp [t,done,e])
    have b := ih t
    have eq : done is t=done (i::is) s := by
      funext j
      by_cases hj : j∈is <;> simp [done,t,hj]
    rw [eq] at b
    refine (a.seq b).mono ?_
    simp only [execCost,List.map_cons,List.sum_cons]
    suffices bill : (List.map (fun j=>(t j).length+3) is).sum ≤
        (List.map (fun j=>(s j).length+3) is).sum by omega
    have each (j : I) : (t j).length+3 ≤ (s j).length+3 := by
      by_cases h : j=i <;> simp [t,done,h]
    clear a b eq ih
    induction is with
    | nil => exact le_rfl
    | cons j is ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (each j) ih

end Clear
end BitTape.Private

namespace BitTape.Private.RawPair
open BitXCode (T)
open BitYFeasible (Small)
open TreeIO (width token)

theorem small {S : Type} {w : S→ℕ} {x : S→T} {k a b n : S→ℕ} (p : T)
    (hx : Small w (fun s=>width (x s))) (hk : Small w (fun s=>(k s).size))
    (ha : Small w (fun s=>(a s).size)) (hb : Small w (fun s=>(b s).size)) (hn : Small w n) :
    Small w (fun s=>price p (x s) (k s) (a s) (b s) (n s)) := by
  have c (j : ℕ) := Small.const (w:=w) j
  have xx : Small w (fun s=>(token (x s)).size) := by simpa only [TreeIO.size] using hx
  have packed : Small w (fun s=>(BitYBatch.pack (k s) 0).size) := by
    simp only [BitYBatch.size_pack,Nat.size_zero,add_zero]
    exact ((c 2).mul hk).add (c 2)
  have visit := ((((c 40).mul hx).add hn).add (c 20))
  have mount := ((c (BitXCursor.Heap.mountOps (boot p)).length).add ((c 9).mul xx)).add ((c 11).mul hk)
  have gas := (((mount.add (c 15)).add (c 12)).add (c 8)).add (((c 93).mul visit).add (c 6))
  exact Pair.price_small xx packed gas ha hb

end BitTape.Private.RawPair
