module

public import BitYClockGenerate
public import BitYBatchBase

@[expose] public section

/-! Build the exact self-delimiting second input expected by the batch
interpreter. The two digit strings are traversed once. -/
namespace BitYParameters
open BitXCode BitXHeap BitYCost BitYFeasible BitYBatch
set_option maxHeartbeats 2400000

def high : T :=
  .branch .arg (.literal (.bits [true])) (.mk (.fst .arg) (.app .self (.snd .arg)))

def interleave : T :=
  .branch (.fst .arg) (.mk (.literal .nil) (.app (.lam high) (.snd .arg)))
    (.mk (.literal (.bit true)) (.mk (.fst (.fst .arg))
      (.app .self (.mk (.snd (.fst .arg)) (.snd .arg)))))

theorem high_count (w : Word) (c : T) :
    Within high (.pair (.bits w) (.pair high c)) (.bits (w ++ [true])) (13*w.length+4) := by
  induction w with
  | nil => exact (Within.no .arg .literal).mono (by decide)
  | cons b t ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact (Within.yes .arg (.mk Within.arg.left
      (.app Within.self Within.arg.right ih))).mono (by omega)

theorem tag_count (v w : Word) (c : T) :
    Within interleave (.pair (.pair (.bits v) (.bits w)) (.pair interleave c))
      (.bits (tagged v ++ [false] ++ w ++ [true])) (23*v.length + 13*w.length + 15) := by
  induction v with
  | nil =>
    exact (Within.no Within.arg.left (.mk .literal
      (.app .lam Within.arg.right (high_count w _)))).mono (by omega)
  | cons b t ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact (Within.yes Within.arg.left (.mk .literal (.mk Within.arg.left.left
      (.app Within.self (.mk Within.arg.left.right Within.arg.right) ih)))).mono (by omega)

theorem pack_count {a b ρ : T} {i j k B : ℕ}
    (u : Within a ρ (num k) i) (v : Within b ρ (num B) j) :
    Within (.app (.lam interleave) (.mk a b)) ρ (num (pack k B))
      (i+j+23*k.size+13*B.size+18) := by
  have h := tag_count (encode k.size k) (encode B.size B) ρ
  rw [encode_length,encode_length] at h
  rw [num,pack_word]
  exact (Within.app .lam (.mk u v) h).mono (by omega)

theorem packed {S : Type} {e : S → T} {w k b : S → ℕ} (a : Num e w k) (l : Num e w b) :
    Num e w (fun s => pack (k s) (b s)) := by
  constructor
  · simp only [size_pack]
    exact (((Small.const 2).mul a.width).add l.width).add (.const 2)
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,r⟩ := l.fast
  exact ⟨.app (.lam interleave) (.mk p q),_,
    (((hp.add hq).add ((Small.const 23).mul a.width)).add
      ((Small.const 13).mul l.width)).add (.const 18),fun s c => pack_count (h s c) (r s c)⟩

end BitYParameters
#print axioms BitYParameters.packed
