module

public import BitTapeOpeningParse
public import BitYBatchBase

@[expose] public section

/-! Build the opening tree header from the retained numerical input and
packed index. The untagger stops at the separator before the budget. -/
namespace BitTape.OpenBoot
open BitXCode BitYCost
open BitXCursor.Heap (inputCode)

def untag : T :=
  .branch (.fst .arg) (.literal .nil)
    (.mk (.fst (.snd .arg)) (.app .self (.snd (.snd .arg))))

private theorem untag_counted (w rest : List Bool) (ρ : T) :
    Within untag (TreeIO.frame untag (.bits (BitYBatch.tagged w ++ false::rest)) ρ) (.bits w) (16*(w.length+1)) := by
  induction w with
  | nil =>
    have t : Within (.fst .arg) (TreeIO.frame untag (.bits (false::rest)) ρ) .nil 3 := Within.arg.left
    exact (Within.no t Within.literal).mono (by decide)
  | cons b w ih =>
    let s := TreeIO.frame untag (.bits (true :: b :: (BitYBatch.tagged w ++ false::rest))) ρ
    have a : Within .arg s (.bits (true :: b :: (BitYBatch.tagged w ++ false::rest))) 2 := Within.arg
    have u : Within (.app .self (.snd (.snd .arg))) s (.bits w) (2+4+16*(w.length+1)+1) :=
      Within.app Within.self a.right.right ih
    exact (Within.yes a.left (Within.mk a.right.left u)).mono (by simp; omega)

def indexCode : T := .app (.literal (.pair untag .nil)) (.fst (.snd .env))
def headerCode : T := .mk (.literal .nil) (.mk indexCode (.fst .env))

def code : T := .mk (.app (.literal (.pair TreeIO.write .nil)) (.mk headerCode (.literal .nil))) (.literal (num 1))

def payload (N k : ℕ) := Opening.buffer k N []

def visits (N k : ℕ) := 16*(k.size+1)+40*TreeIO.width (payload N k)+24

theorem counted (N k B : ℕ) :
    Within code (inputCode N (BitYBatch.pack k B) [])
      (.pair (num (TreeIO.token (payload N k))) (num 1)) (visits N k) := by
  let ρ := inputCode N (BitYBatch.pack k B) []
  have n : Within (.fst .env) ρ (num N) 2 := Within.env.left
  have j : Within (.fst (.snd .env)) ρ (.bits (BitYBatch.packedWord k B)) 3 := by
    rw [←BitYBatch.pack_word k B]
    exact Within.env.right.left
  have u := untag_counted (BitXHeap.encode k.size k) (BitXHeap.encode B.size B++[true]) .nil
  rw [BitXHeap.encode_length] at u
  have index : Within indexCode ρ (num k) (1+3+16*(k.size+1)+1) := by
    simp only [BitYBatch.packedWord,List.append_assoc,List.singleton_append] at j
    have h := Within.app Within.literal j u
    exact h
  have q :=
    Within.mk (Within.literal (y:=.nil)) (Within.mk index n)
  change Within headerCode ρ (payload N k) _ at q
  have w := TreeIO.writes (payload N k) [] .nil
  rw [List.append_nil] at w
  have r := Within.app Within.literal (Within.mk q Within.literal) w
  rw [←TreeIO.number] at r
  exact (Within.mk r Within.literal).mono (by unfold visits; omega)

theorem width_bound (N k : ℕ) : TreeIO.width (payload N k)≤4*(N.size+k.size)+5 := by
  unfold payload Opening.buffer Opening.head
  rw [TreeIO.pair_width,TreeIO.pair_width]
  have h := Genus.width_num k
  have g := Genus.width_num N
  change 1+(TreeIO.width (num k)+TreeIO.width (num N)+1)+1 ≤ _
  omega

end BitTape.OpenBoot
