module

public import BitTapeOpeningStart
public import BitTapePreHitMainFront
public import BitTapeOrderControl

@[expose] public section

noncomputable section
namespace BitTape.Opening.Post
open BitTape.Compact (Stack bin)
open BitTape.PreHit.Main
open BitTape.PreHit.Main.Front (Wide Mem bank)
open BitTape.PreHit
open BitPublicAttempt (Ready)
open BitXHeap (Safe)
open BitYBackend (Final Rate)
open ReachedVerifiedFactorOutput (Factor)
open FifthIncomingNormalization (M)
open BitYCutoff (f)
open BitZPrice (index)
open Filter
set_option maxHeartbeats 3800000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
variable {k N n : ℕ} {u w t : List Bool}

def mount : Link Stack Wide where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | _ => none
  forward := by intro i j e;cases e;rfl
  backward := by rintro (i|j) t e <;> cases e;rfl

def parsed (k N d : ℕ) (u : List Bool) :=
  bank (Opening.stage N (index k N) (f k N) d u) (fun _ => [])

def has (v : View Wide Cell) := (v (.inl .d)).isSome
def skip := (Order.Control.one (fun (_ : View Wide Cell) _ => .stay)).draw

variable (B : Draw.Block Wide)

def program := (mount.drawSub start).seq (Draw.Block.choose has skip B)
def time (k N n : ℕ) := price k N+1+(n+3)

def Direct (k N : ℕ) (u t : List Bool) (n : ℕ) : Prop :=
  ∃ (v : Mem) (xs : List Bool) (d : ℕ), B.Exec (parsed k N 0 u) v xs n ∧ xs <+: t ∧ Safe N d ∧
    v (.inl .x)=bin N ∧ v (.inl .d)=bin d

def Enter (k N : ℕ) (u t : List Bool) (n : ℕ) [NeZero N] : Prop :=
  ∃ (z : Final k N) (c : Store Stack Cell) (xs tail : List Bool) (d : Factor N),
    B.Exec (parsed k N 0 u) (bank c (Joined.initial z)) xs n ∧ c .d=[] ∧
    xs++z.call.tail <+: t ∧ (z.scalars.map Prod.fst).Pairwise (·<·) ∧
    Stage.Paid z.call z.call.mark tail ∧ Stage.Completed z d

abbrev Opens (k N : ℕ) (d : ℕ) (u : List Bool) :=
  (mount.drawSub start).Exec (Front.source k N) (parsed k N d u) u (price k N)

theorem bypass {d : ℕ} (run : Opens k N d u) (proper : Safe N d) (t : List Bool) (n : ℕ) :
    Front.Direct (program B) k N (u++t) (time k N n) := by
  have h : has (peek (parsed k N d u))=true := by
    change (bin d).head?.isSome=true
    have nz : bin d ≠ [] := by
      intro e
      have h := congrArg List.length e
      rw [Compact.bin_len,List.length_nil] at h
      have := Nat.size_eq_zero.mp h
      have := proper.1
      omega
    cases e : bin d <;> first | rfl | cases (nz e)
  have a : skip.Exec (parsed k N d u) (parsed k N d u) [] 1 :=
    (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have p := run.seq (Draw.Block.choose_yes (D:=B) h a)
  rw [List.append_nil] at p
  exact ⟨_,u,d,p.mono (by unfold time;omega),⟨t,rfl⟩,proper,rfl,rfl⟩

theorem forward {v : Mem} {xs : List Bool} (run : Opens k N 0 u) (g : B.Exec (parsed k N 0 u) v xs n) :
    (program B).Exec (Front.source k N) v (u++xs) (time k N n) :=
  (run.seq (Draw.Block.choose_no (P:=skip) (cond:=has) rfl g)).mono (by unfold time;omega)

theorem direct (run : Opens k N 0 u) (h : Direct B k N u t n) :
    Front.Direct (program B) k N (u++t) (time k N n) := by
  obtain ⟨v,x,d,p,⟨y,e⟩,safe,a,b⟩ := h
  exact ⟨v,_,d,forward B run p,⟨y,by rw [List.append_assoc,e]⟩,safe,a,b⟩

theorem enter [NeZero N] (run : Opens k N 0 u) (h : Enter B k N u t n) :
    Front.Enter (program B) k N (u++t) (time k N n) := by
  obtain ⟨z,c,x,l,d,p,no,⟨y,e⟩,rest⟩ := h
  exact ⟨z,c,_,l,d,forward B run p,no,⟨y,by simpa only [List.append_assoc] using congrArg (fun l : List Bool => u ++ l) e⟩,rest⟩
end BitTape.Opening.Post
#print axioms BitTape.Opening.Post.enter
