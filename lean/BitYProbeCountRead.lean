module

public import BitProbePackedReader
public import BitYMetadataNat
public import BitYMetadataVector
public import BitXCodeRec

@[expose] public section

/-! Direct execution of a single reached packed probe read. The
suffix is kept by reference. No hypothesis on its length is used. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible BitProbePackedReader NativeProbeFairBits
set_option maxRecDepth 6000

def gather : T :=
  let k := T.fst .arg
  let bits := T.fst (.snd .arg)
  let acc := T.snd (.snd .arg)
  .branch k (.mk acc bits)
    (.branch bits (.literal .nil) (.app .self
      (.mk (.app predCode k) (.mk (.snd bits) (.mk (.fst bits) acc)))))

def gathered : Option (List Bool × List Bool) → T
  | none => .nil
  | some (v,t) => .pair (.bits v) (.bits t)

def readFee (k : ℕ) := k*(15*k.size+50)+13

theorem gather_count (k : ℕ) (bits acc : List Bool) (c : T) :
    Within gather (.pair (.pair (num k) (.pair (.bits bits) (.bits acc))) (.pair gather c))
      (gathered (collect k bits acc)) (readFee k) := by
  induction k generalizing bits acc with
  | zero =>
    rw [collect,gathered,num_zero]
    exact (Within.no Within.arg.left (Within.arg.right.right.mk Within.arg.right.left)).mono
      (by decide)
  | succ k ih =>
    have cap : readFee k + (15*(k+1).size+50) ≤ readFee (k+1) := by
      unfold readFee
      rw [Nat.succ_mul k]
      have z := Nat.mul_le_mul_left k (show 15*k.size+50 ≤ 15*(k+1).size+50 by
        have := Nat.size_le_size (show k ≤ k+1 by omega)
        omega)
      omega
    apply Within.mono _ cap
    cases bits with
    | nil =>
      rw [collect,gathered]
      exact (Within.arg.left.positive (Nat.succ_pos k)
        (Within.no Within.arg.right.left .literal)).mono (by omega)
    | cons a t =>
      rw [collect]
      let env := T.pair (.pair (num (k+1)) (.pair (.bits (a::t)) (.bits acc))) (.pair gather c)
      have hk : BitXHeap.Tree.Counted (.fst .arg) env (num (k+1)) 3 := .fst (.fst .env)
      have pred := BitYArithmetic.pred_counted hk
      rw [Nat.add_sub_cancel] at pred
      exact (Within.arg.left.positive (Nat.succ_pos k)
        (Within.yes Within.arg.right.left (Within.app Within.self
          (Within.mk pred (Within.mk Within.arg.right.left.right
            (Within.mk Within.arg.right.left.left Within.arg.right.right))) (ih t (a::acc))))).mono
        (by omega)

def prepared (k : ℕ) : Option (Bits k × List Bool) → T
  | none => .nil
  | some (v,t) => .pair (.bits (List.ofFn v)) (.bits t)

theorem collect_len (k : ℕ) (bits acc v t : List Bool)
    (h : collect k bits acc = some (v,t)) : v.length = k+acc.length := by
  induction k generalizing bits acc with
  | zero => simp [collect] at h; simp [← h.1]
  | succ k ih =>
    cases bits with
    | nil => simp [collect] at h
    | cons a b =>
      have z := ih b (a::acc) h
      rw [List.length_cons] at z
      omega

theorem read_eq_gather (k : ℕ) (bits : List Bool) :
    prepared k (BitProbePackedReader.read k bits) = gathered (collect k bits []) := by
  unfold BitProbePackedReader.read
  cases h : collect k bits [] with
  | none => rfl
  | some z =>
    obtain ⟨v,t⟩ := z
    have len := collect_len k bits [] v t h
    simp only [List.length_nil,Nat.add_zero] at len
    subst k
    simp only [Option.bind_some,List.size_toArray,dite_true,prepared,gathered]
    congr 2
    apply List.ext_getElem List.length_ofFn
    intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_toArray]

theorem input_eq {bits : List Bool} {x : T} (h : RL RB bits x) : x = T.bits bits := by
  induction bits generalizing x with
  | nil => exact h
  | cons a t ih =>
    obtain ⟨_,_,rfl,rfl,v⟩ := h
    rw [ih v]
    rfl

def atBit : T :=
  let v := T.fst .arg
  let i := T.snd .arg
  .branch i (.fst v) (.app .self (.mk (.snd v) (.app predCode i)))

theorem bit_count (k : ℕ) (f : Bits k) (i : Fin k) (c : T) :
    Within atBit (.pair (.pair (.bits (List.ofFn f)) (num i.val)) (.pair atBit c))
      (.bit (f i)) (readFee k) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ]
    have cap : readFee k + (15*(k+1).size+50) ≤ readFee (k+1) := by
      unfold readFee
      rw [Nat.succ_mul k]
      have z := Nat.mul_le_mul_left k (show 15*k.size+50 ≤ 15*(k+1).size+50 by
        have := Nat.size_le_size (show k ≤ k+1 by omega)
        omega)
      omega
    apply Within.mono _ cap
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Within.no Within.arg.right Within.arg.left.left).mono (by omega)
    · let env := T.pair (.pair (.bits (f 0 :: List.ofFn (fun j : Fin k => f j.succ)))
        (num (j.val+1))) (.pair atBit c)
      have hc : BitXHeap.Tree.Counted (.snd .arg) env (num (j.val+1)) 3 := .snd (.fst .env)
      have pred := BitYArithmetic.pred_counted hc
      rw [Nat.add_sub_cancel] at pred
      have sz := Nat.size_le_size (show j.val+1 ≤ k+1 by omega)
      exact (Within.arg.right.positive (Nat.succ_pos j.val) (Within.app Within.self
        (Within.arg.left.right.mk pred) (ih (fun j => f j.succ) j))).mono (by omega)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.bit_count
