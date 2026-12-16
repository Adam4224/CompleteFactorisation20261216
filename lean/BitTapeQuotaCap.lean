module

public import BitTapeQuotaRun
public import BitTapeQuotaScreen

@[expose] public section

namespace BitTape.Quota
open BitTape.Compact (Stack bin source setup)
open BitXHeap (Safe encode)
open Arena (L tally)
open Draw (Covers)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def initialized (N j b : ℕ) := setup (bin N) (bin j) (bin b) (tally b) [] (bin N)
def prepare := (Compact.link.subcall Expand.block).seq (Block.copy .x .flag (by nofun))
def initCost (N b : ℕ) := Expand.price b.size b+1+(3*N.size+4)

theorem init_exec (N j b : ℕ) :
    prepare.Exec (source N j b) (initialized N j b) (initCost N b) := by
  let t := setup (bin N) (bin j) (bin b) (tally b) [] []
  have a := Compact.link.subrun (Expand.exec (Nat.lt_size_self b)) (m:=source N j b) (s:=t)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have u := Block.copy_exec (a:=bin N) (m:=t) (s:=initialized N j b) .x .flag (by nofun)
    rfl rfl rfl (by intro i h; cases i <;> first | rfl | cases (h rfl))
  rw [Compact.bin_len] at u
  exact a.seq u

variable (B : Draw.Block Stack)

def link : Link (Port B) Stack where
  toSlot
    | none => some .clock
    | some (.inl .x) => some .flag
    | some (.inl .j) => some .j
    | some (.inl .f) => some .f
    | some (.inl .d) => some .d
    | _ => none
  fromSlot
    | .x => none
    | .clock => some none
    | .j => some (some (.inl .j))
    | .f => some (some (.inl .f))
    | .d => some (some (.inl .d))
    | .flag => some (some (.inl .x))
  forward := by
    rintro (_|(i|a)) j e
    · cases e; rfl
    · cases i <;> cases e <;> rfl
    · cases e
  backward := by intro j i h; cases j <;> cases h <;> rfl

noncomputable section
def block := (prepare.draw.seq ((link B).drawSub (program B))).seq screen
def fee (N j b : ℕ) := initCost N b+1+cost N j b+1+screenCost N.size (b+1)

theorem bounded (N j b : ℕ) (w : Stream) :
    ∃ d xs, (block B).Exec (source N j b) (Compact.output N d) xs (fee N j b) ∧
      Covers w 0 xs ∧ (∀ u, d=some u → Safe N u) ∧ (Win B N j b w → d.isSome=true) := by
  obtain ⟨x,xs,a,c,le,v⟩ := result B N j b w
  have u := (link B).drawRun a (m:=initialized N j b) (s:=raw N x)
    (by rintro (_|(i|t)); · rfl
        · cases i <;> rfl
        · rfl)
    (by rintro (_|(i|t)); · rfl
        · cases i <;> rfl
        · rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have t := ((init_exec N j b).draw.seq u).seq (screen_exec N x)
  rw [List.nil_append,List.append_nil] at t
  refine ⟨_,_,t.mono (by unfold fee screenCost;omega),c,fun _ => safe,?_⟩
  intro win
  obtain ⟨d,h,rfl⟩ := v win
  rw [accept h];rfl

end
end BitTape.Quota
#print axioms BitTape.Quota.bounded
