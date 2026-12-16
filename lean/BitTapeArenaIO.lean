module

public import BitTapeArenaAccess

@[expose] public section

namespace BitTape.Arena
variable {r t p d : ℕ} {m s : Store (Stack r) Cell}
set_option maxHeartbeats 2200000

def readField (f : Slot) (i : Stack r) (j : Fin r) (di : i≠.data) : Block (Stack r) :=
  (((Block.copy (.ptr j) .addr (by nofun)).seq (access f false .find)).seq
    (Block.clear i)).seq (Block.move .data i di.symm)

theorem readField_exec (f : Slot) (i : Stack r) (j : Fin r)
    (di : i≠.data) (g : ℕ → ℕ) (le : p≤t)
    (mx : m (.mem f)=table g t) (mj : m (.ptr j)=tally p)
    (ma : m .addr=[]) (md : m .data=[])
    (si : s i=tally (g p)) (same : ∀ k, k≠i → m k=s k) :
    (readField f i j di).Exec m s (3*p+2*(table g t).length+(m i).length+4*g p+20) := by
  have a := duplicate (by nofun) mj ma
  have b := access_exec (m:=changeAt m .addr (tally p))
    (s:=changeAt m .data (tally (g p))) f (Memory.load_run g le)
    ((other _ (by nofun) _).trans mx) (changed _ _ _) ((other _ (by nofun) _).trans md)
    ((other _ (by nofun) _).trans mx) ((other _ (by nofun) _).trans ma) (changed _ _ _)
    (fun k _ h e => (other _ h _).trans (other _ e _).symm)
  have c := clean (other m di (tally (g p)))
  have u := Block.move_exec (s:=s) .data i di.symm
    ((other (changeAt m .data (tally (g p))) di.symm []).trans (changed _ _ _))
    (changed _ _ _) ((same _ di.symm).symm.trans md) si
    (fun k e h => (other _ h _).trans ((other _ e _).trans (same k h)))
  apply (((a.seq b).seq c).seq u).mono
  simp only [length_tally]
  omega

def writeField (f : Slot) (i : Fin r) (j : Stack r) (dj : j≠.data) : Block (Stack r) :=
  ((Block.copy (.ptr i) .addr (by nofun)).seq (Block.copy j .data dj)).seq
    (access f true .replace)

theorem writeField_exec (f : Slot) (i : Fin r) (j : Stack r)
    (dj : j≠.data) (aj : j≠.addr) (g h : ℕ → ℕ) (le : p≤t)
    (atP : p ≠ 0 → h p=d) (rest : ∀ k≤t, k≠p ∨ p=0 → h k=g k)
    (mx : m (.mem f)=table g t) (mi : m (.ptr i)=tally p) (mj : m j=tally d)
    (ma : m .addr=[]) (md : m .data=[])
    (sy : s (.mem f)=table h t) (same : ∀ k, k≠.mem f → m k=s k) :
    (writeField f i j dj).Exec m s (3*p+2*(table g t).length+4*d+15) := by
  have a := duplicate (by nofun) mi ma
  have b := duplicate dj ((other m aj (tally p)).trans mj) ((other _ (by nofun) _).trans md)
  have c := access_exec (m:=changeAt (changeAt m .addr (tally p)) .data (tally d))
    (s:=s) f (Memory.save_run g h le atP rest)
    ((other _ (by nofun) _).trans ((other _ (by nofun) _).trans mx))
    ((other _ (by nofun) _).trans (changed _ _ _)) (changed _ _ _) sy
    ((same _ (by nofun)).symm.trans ma) ((same _ (by nofun)).symm.trans md)
    (fun k e v w => (other _ w _).trans ((other _ v _).trans (same _ e)))
  apply ((a.seq b).seq c).mono
  simp only [length_tally]
  omega

end BitTape.Arena
#print axioms BitTape.Arena.readField_exec
#print axioms BitTape.Arena.writeField_exec
