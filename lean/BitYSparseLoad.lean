module

public import BitYSparseTrial
public import BitYSparseInterface

@[expose] public section

/-! Loading a packed buffer keeps each resident packed word, discards
its packet key, and builds the vector trie in one traversal. -/
namespace BitYSparseCore
open BitXCode BitYCost BitYSparseCode
open BitSparseCorePrice (Packed Vector)
open BitSparseLiveReserve (Mounted)
open BitSparsePackedPacket (Packet Buffer load loadCost)
open BitSparsePaidMounted (core coreBudget)
open SparseSolverField (width)
open SparseSequentialProducts (edges)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {m c n w i j k : ℕ} {x y z p q r ρ : T}

open BitSparseCorePrice (unpack)
open BitSparsePackedInput (Words codes)
open SparseSupportTranspose (Table)
open BitYTrie (fromListCode from_list_counted)

theorem repack (a : Packed w) : BitSparseCorePrice.pack (unpack a)=a := by
  obtain ⟨v,h⟩ := a
  unfold BitSparseCorePrice.pack BitSparseIndexed.tabulate unpack Table.get
  congr 1
  apply Array.ext
  · rw [Array.size_ofFn,h]
  · intro i hi hj
    rw [Array.getElem_ofFn]

theorem load_data (a : Buffer w n) : (load a).value.data=(a.data.map Prod.snd).toArray := by
  rw [(load a).agrees]
  apply Array.ext
  · rw [Table.exactSize,List.size_toArray,List.length_map,a.length_eq]
  · intro i hi hj
    have li : i<a.data.length := by simpa only [List.size_toArray,List.length_map] using hj
    have lc : i<(codes a.data).toArray.size := by
      simpa only [List.size_toArray,codes,List.length_map] using li
    simp only [BitSparseCoreMounted.load,BitSparseIndexed.tabulate,Array.getElem_ofFn,
      Array.getElem?_eq_getElem lc,Option.map_some,Option.getD_some]
    simp only [List.getElem_toArray,codes,List.getElem_map,repack]

theorem load_work (a : Buffer w n) : (load a).work=loadCost n w := by
  simp [load,loadCost,BitSparsePaidFold.tab,BitSparsePaidFold.charge,BitSparseIndexed.get_tabulate,
    ←List.ofFn_id,List.map_ofFn]

def valuesBody : T := .branch .arg (lit 0)
  (.mk (.snd (.fst .arg)) (.app .self (.snd .arg)))

theorem values_counted {a : Words w} (ha : RWords w a x) (ρ : T) :
    ∃ u,Within valuesBody (push x valuesBody ρ) u ((a.length+1)*16) ∧
      TapeRep w (a.map Prod.snd) u := by
  induction a generalizing x with
  | nil =>
    change x=.nil at ha
    subst x
    exact ⟨.nil,(Within.arg.no .literal).mono (by simp),rfl⟩
  | cons d a ih =>
    obtain ⟨v,x,rfl,hv,hx⟩ := ha
    obtain ⟨m,u,rfl,_,hu⟩ := hv
    obtain ⟨t,et,ht⟩ := ih hx
    refine ⟨_,(Within.arg.yes (Within.arg.left.right.mk
      (Within.self.app Within.arg.right et))).mono ?_,_,_,rfl,hu,ht⟩
    rw [List.length_cons]
    omega

def loadPrice (n w : T) : T :=
  plus (plus (times n (plus (times w (lit 12)) (times (lit 4) w))) (times (lit 4) n))
    (times (lit 6) (inc n))
def loadCounter (n w : ℕ) := 100*(n+1)*(w+1)
def counterCost (n w : ℕ) :=
  let B := loadCounter n w
  B.size*(64*B.size+60)+20*tick B+512

theorem load_price (en : Within p ρ (num n) 4) (ew : Within q ρ (num w) 4) :
    Within (loadPrice p q) ρ (num (loadCost n w)) (counterCost n w) := by
  let B := loadCounter n w
  have a := times_eval ew (Within.literal (y:=num 12))
  have b := times_eval (Within.literal (y:=num 4)) ew
  have d := times_eval (Within.literal (y:=num 4)) en
  have wn : w*12+4*w≤B := by unfold B loadCounter; nlinarith
  have le : n+1≤B := by unfold B loadCounter; nlinarith
  have ok : loadCost n w≤B := by unfold B loadCounter loadCost; nlinarith
  have first := times_eval en (plusB a b wn)
  have last := times_eval (Within.literal (y:=num 6)) (inc_eval en le)
  have sub := plusB first d (show n*(w*12+4*w)+4*n≤B by unfold loadCost at ok; omega)
  apply (plusB sub last ok).mono
  have sn := Nat.size_le_size (show n≤B by omega)
  have sw := Nat.size_le_size (show w≤B by omega)
  have := Nat.size_le_size le
  have := Nat.mul_le_mul sn (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.size_le_size wn)) 60)
  rw [show Nat.size 12=4 by decide,show Nat.size 4=3 by decide,show Nat.size 6=3 by decide]
  change _ ≤ B.size*(64*B.size+60)+20*tick B+512
  unfold tick
  omega

def loadBody : T :=
  receipt (.mk (.app fromListCode (.app (.lam valuesBody) (.fst (.snd .arg)))) (lit 0))
    (loadPrice (.fst (.fst .arg)) (.snd (.fst .arg)))
def loadCode (n w a : T) : T := walk loadBody (.mk n w) a
def loadTime (n w : ℕ) :=
  (n+1)*16+n*(56*n.size+64)+counterCost n w+40

theorem load_counted {a : Buffer w n} (ha : RBuffer w n a x)
    (en : Within p ρ (num n) i) (ew : Within q ρ (num w) j) (ea : Within r ρ x k) :
    ∃ t,Within (loadCode p q r) ρ (paid t (load a).work)
      (i+j+k+loadTime n w) ∧ RVector n w (load a).value t := by
  let env := push (.pair (.pair (num n) (num w)) x) loadBody ρ
  have width : Within (.snd (.fst .arg)) env (num w) 4 := Within.arg.left.right
  obtain ⟨u,eu,hu⟩ := values_counted ha.1 env
  have field : Within (.fst (.snd .arg)) env x.left 4 := Within.arg.right.fst
  obtain ⟨_,le,e⟩ := Within.lam.app field eu
  obtain ⟨t,c,ec,ht,lc⟩ := from_list_counted hu e
  rw [List.length_map,a.length_eq] at lc
  rw [a.length_eq] at le
  rw [←load_data a] at ht
  have bill := load_price Within.arg.left.left width
  rw [←load_work a] at bill
  have ret := paid_eval ((exact_cost ec).mk (Within.literal (y:=.nil))) bill
  exact ⟨_,(Within.lam.app ((en.mk ew).mk ea) ret).mono (by unfold loadTime; omega),ht,rfl,trivial⟩

end BitYSparseCore
set_option linter.hashCommand false in
#print axioms BitYSparseCore.load_counted
