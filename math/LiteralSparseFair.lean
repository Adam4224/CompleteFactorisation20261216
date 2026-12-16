module

public import LiteralSparsePacket

@[expose] public section

/-! Astra 6.2. The left-to-right sparse-solver serialization is an
equivalence onto all bit words of the physical occupied dimensions. -/
namespace LiteralSparseFair
open LiteralSparsePacket KalaiExactCoin SparseSolverField SparseSequentialProducts
open LiteralLatePivotPhase (Packet)
open scoped Classical
set_option maxHeartbeats 6300000
set_option maxRecDepth 17000
set_option synthInstance.maxSize 8192

abbrev Raw (n : ℕ) := {w : List Bool // w.length=n}

def asWord : (n : ℕ)→(w : List Bool)→w.length=n→Word n
  | 0,_,_ => ()
  | n+1,[],h => False.elim (by cases h)
  | n+1,b::w,h => (b,asWord n w (Nat.succ.inj h))

theorem encode_asWord {n : ℕ} (q : Raw n) : encode n (asWord n q.val q.property)=q.val := by
  obtain ⟨w,len⟩ := q
  subst n
  induction w with
  | nil => rfl
  | cons b w ih => simpa only [List.length_cons,asWord,encode] using congrArg (b::·) ih

theorem asWord_encode {n : ℕ} (w : Word n) : asWord n (encode n w) (encode_length n w)=w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    simp only [encode,asWord,ih]
    rfl

def rawEquiv (n : ℕ) : Word n≃Raw n where
  toFun w := ⟨encode n w,encode_length n w⟩
  invFun q := asWord n q.val q.property
  left_inv := asWord_encode
  right_inv q := Subtype.ext (encode_asWord q)

noncomputable instance rawFinite (n : ℕ) : Fintype (Raw n) := Fintype.ofEquiv (Word n) (rawEquiv n)

private theorem coord_injective {T : Type*} (n : ℕ) :
    Function.Injective (coordinates (n:=n) (V:=T)) := by
  intro f g h
  funext i
  have eq := congrArg (fun xs=>xs[i.val]?) h
  simp only [coords_ofFn,List.getElem?_ofFn,dif_pos i.isLt] at eq
  exact congrArg Prod.snd (Option.some.inj eq)

theorem injective {j r c w : ℕ} :
    Function.Injective (write (j:=j) (r:=r) (c:=c) (w:=w)) := by
  intro s t eq
  have e := congrArg (fun x=>LiteralSparsePacket.read j r c w (x++[])) eq
  change LiteralSparsePacket.read j r c w (write s++[])=LiteralSparsePacket.read j r c w (write t++[]) at e
  rw [roundtrip,roundtrip] at e
  have g := congrArg Prod.fst (Option.some.inj e)
  rcases s with ⟨sm,⟨sd,se⟩,⟨sv,su⟩⟩
  rcases t with ⟨tm,⟨td,te⟩,⟨tv,tu⟩⟩
  have mark : sm=tm := value_injective j (congrArg Packet.mark g)
  have left : sd=td := coord_injective r (congrArg Packet.left g)
  have right : se=te := coord_injective c (congrArg Packet.right g)
  have vector : sv=tv := coord_injective r (congrArg Packet.vector g)
  have test : su=tu := coord_injective r (congrArg Packet.test g)
  exact Prod.ext mark (Prod.ext (Prod.ext left right) (Prod.ext vector test))

theorem vector_card (r w : ℕ) : Fintype.card (Fin r→Seed.Bits w)=2^(r*w) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card,←pow_mul,Nat.mul_comm]

noncomputable def fair (j r c w : ℕ) :
    Word j×Seed.Tape w (Fin r) (Fin c)≃Raw (j+(3*r+c)*w) :=
  Equiv.ofBijective (fun t=>⟨write t,write_length t⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun _ _ h=>injective (congrArg Subtype.val h),by
        rw [←Fintype.card_congr (rawEquiv _),word_card]
        simp only [Seed.Tape,Fintype.card_prod,word_card,vector_card,←pow_add]
        congr 1
        ring⟩)

theorem original (j r c w : ℕ) (p : List Bool→Prop) :
    PrivateVirtualUniform.prob (fun t : Word j×Seed.Tape w (Fin r) (Fin c)=>p (write t)) =
      PrivateVirtualUniform.prob (fun t : Raw (j+(3*r+c)*w)=>p t.val) :=
  PrivateVirtualUniform.prob_equiv (fair j r c w) (fun t=>p t.val)

theorem vec_consumes {w i n : ℕ} {bits tail : List Bool} {q : SparseSequentialBits.Tape w}
    (hit : readVec w i n bits=some (q,tail)) : tail.length+n*w=bits.length := by
  induction n generalizing i bits tail q with
  | zero =>
    rw [readVec] at hit
    obtain ⟨_,eq⟩ := Prod.mk.inj (Option.some.inj hit)
    rw [←eq,Nat.zero_mul,Nat.add_zero]
  | succ n ih =>
    cases e : readWord w bits with
    | none => simp [readVec,e] at hit
    | some p =>
      obtain ⟨a,z⟩ := p
      cases h : readVec w (i+1) n z with
      | none => simp [readVec,e,h] at hit
      | some b =>
        obtain ⟨wrd,suffix⟩ := b
        have out : some ((i,readCode w a)::wrd,suffix)=some (q,tail) := by
          simpa only [readVec,e,h] using hit
        have tailEq := congrArg Prod.snd (Option.some.inj out)
        change suffix=tail at tailEq
        have first := read_word_length e
        have rest := ih h
        rw [←tailEq,Nat.succ_mul]
        omega

theorem consumes {j r c w : ℕ} {bits tail : List Bool} {t : Packet w}
    (hit : LiteralSparsePacket.read j r c w bits=some (t,tail)) : tail.length+(j+(3*r+c)*w)=bits.length := by
  unfold LiteralSparsePacket.read at hit
  cases e : readWord j bits with
  | none => rw [e] at hit; cases hit
  | some e' =>
    obtain ⟨mark,a⟩:=e'
    cases ea : readVec w 0 r a with
    | none => simp [e,ea] at hit
    | some ea' =>
      obtain ⟨left,b⟩:=ea'
      cases eb : readVec w 0 c b with
      | none => simp [e,ea,eb] at hit
      | some eb' =>
        obtain ⟨right,v⟩:=eb'
        cases ev : readVec w 0 r v with
        | none => simp [e,ea,eb,ev] at hit
        | some ev' =>
          obtain ⟨vector,u⟩:=ev'
          cases eu : readVec w 0 r u with
          | none => simp [e,ea,eb,ev,eu] at hit
          | some eu' =>
            obtain ⟨test,z⟩:=eu'
            simp only [e,ea,eb,ev,eu] at hit
            have endEq := congrArg Prod.snd (Option.some.inj hit)
            change z=tail at endEq
            have h0:=read_word_length e
            have h1:=vec_consumes ea
            have h2:=vec_consumes eb
            have h3:=vec_consumes ev
            have h4:=vec_consumes eu
            rw [←endEq, Nat.add_mul,show 3*r*w=3*(r*w) by ring]
            omega


end LiteralSparseFair
set_option linter.hashCommand false in
#print axioms LiteralSparseFair.original
